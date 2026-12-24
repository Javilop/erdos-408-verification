#!/usr/bin/env python3
"""Replay Plasma AI's proof of Erdős 408 and verify the two density questions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile
import time

sys.dont_write_bytecode = True
from targets import NAMES, PILLAI, TESTS, render, require

ROOT = Path(__file__).resolve().parent
REPO = "https://github.com/plasma-ai/erdos-408"
REV = "8ff35f2226e581306b082f30f383afe92e04b4a2"
REGISTERED = "4ea44bf911f8668aec10ec25c4b309e8ed476666"
RECORD = "PALOMAR-2026-10-19-000009"
RECORD_SHA = "ca847648014f54bc64245246576242ceeb53cfaf5cd3670d968d0fe624323161"
LEAN = "470d5ce1400764999581fd26d5d72b00d990b0f4"
MATHLIB = "c55e6e786f49471c72fbddbec5415808896aec1e"
INVENTORY = "780e936a0f788d66e9048c62e9551822ebe364d13d43f0a83b1ef892295be914"
CLOSURE = "14746d4301b6d9b0650c4bf5112cfc95bbcd367eb2110748c8371d8fa5a93dcb"
FC = {
    "7db2ea3b91bfbd0ab620215163e6c488bbb916d5": (
        "25fc2a58962a61050d5c4a67b9116f933c71bfb515859706eaf54a49dce4004a",
        "b4e4f4470637787e108fa7da1ba7d5f1ca4d6cc48e119d84b8a4eb9a80a8e98f"),
    "5f2098d5aa4410777edbbc2d49b5b8671eec7835": (
        "237588b8096eea9c888b5b33b833e98c69717324e196edaf371f26af7df8134d",
        "c38345ab459ac6178e07e32a3a3bb676e35645dda9c5d345877d541286247a4b"),
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
UPSTREAM = ["Erdos408." + n for n in NAMES]
ADAPTER = ["height_eq", "paper_at_one", "paper_elsewhere", "paper_ratio",
           "density_iff", "endpoints", "shift_limit", "positive_iff",
           "transfer_i", "transfer_ii", "positive_i", "positive_ii", "pillai",
           "density_one_neBot", "good_density", "good_limit", "from_rate",
           "level_injective", "level_count", "level_density", "no_exact_constant"]
CONCLUSIONS = [*NAMES[1:], PILLAI, "distribution_up_to", "concentration_up_to", "single_set"]
FLAGS = ["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DwarningAsError=true"]


def run(folder, *args, capture=False):
    return sp.run(args, cwd=folder, check=True, text=True,
                  stdout=sp.PIPE if capture else None).stdout


def git(repo, *args):
    return run(repo, "git", "--no-optional-locks", "-c", "pack.threads=1",
               "-c", "index.threads=1", "-c", "core.autocrlf=false", *args,
               capture=True).strip()


def retry(action):
    for i in range(3):
        try:
            return action()
        except (OSError, sp.CalledProcessError):
            if i == 2:
                raise
            time.sleep(2 ** i)


def fetch(repo, rev):
    retry(lambda: git(repo, "fetch", "-q", "--depth=1", "--no-tags", "origin", rev))
    require(git(repo, "rev-parse", "FETCH_HEAD") == rev, f"Unexpected fetched commit {rev}")


def checkout(repo, url, rev):
    repo.mkdir(parents=True)
    git(repo, "init", "-q")
    git(repo, "remote", "add", "origin", url)
    fetch(repo, rev)
    git(repo, "checkout", "-q", "--detach", rev)
    check_head(repo, rev)
    print("Verified", repo.name, rev)


def check_head(repo, rev):
    require(git(repo, "rev-parse", "HEAD") == rev and
            not git(repo, "status", "--porcelain", "--untracked-files=no"),
            f"Checkout changed: {repo.name}")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def download(url, digest):
    data = retry(lambda: sp.check_output(["curl", "-fsSL", "--max-time", "90", url]))
    require(sha(data) == digest, f"SHA-256 mismatch: {url}")
    return data


def registry(repo):
    raw = download(f"https://data.palomar-registry.org/entries/{RECORD}-v1.json", RECORD_SHA)
    record = json.loads(raw)
    require(record["id"] == RECORD and record["status"] == "registered" and
            record["authors"] == [{"name": "Jacob Parish"}] and
            record["source"]["commit"] == REGISTERED and
            record["source"]["repository_url"] == REPO and
            record["source"]["license"]["detected_identifier"] == "Apache-2.0" and
            record["source"]["license"]["sha256"] == sha((repo / "LICENSE").read_bytes()) and
            record["verification"]["toolchain_commit"] == LEAN and
            record["formalization"]["theorem_names"] == UPSTREAM and
            set(record["formalization"]["permitted_axioms"]) == AXIOMS,
            "Unexpected registry metadata")
    require(git(repo, "diff", "--name-only", REGISTERED, REV, "--").splitlines()
            == ["README.md", "formalization.yaml"], "Registered proof tree changed")
    for name in ["Challenge", "Solution"]:
        code = (repo / (name + ".lean")).read_bytes()
        expected = record["verification"][name.lower() + "_sha256"]
        require(sha(code) == expected, f"{name} differs from registry")
        require(sha(code + b"\n") != expected, "Failed source mutation control")
    print("Verified Palomar v1, Jacob Parish, the license and both registered Lean hashes.")
    print("The only changes through Plasma AI's December revision are README.md and formalization.yaml.")


def screen(text, name):
    # A preliminary check on these pinned files. The dependency audit is in Lean.
    code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", code),
            f"Unexpected token in {name}")


def manifest(repo, names):
    # SHA-256 of a sorted, UTF-8 sha256sum listing (LF, final LF included).
    return sha("".join(sha((repo / name).read_bytes()) + "  " + name + "\n"
                       for name in sorted(names)).encode())


def sources(repo):
    tracked = git(repo, "ls-files").splitlines()
    fixed = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json", "LICENSE"}
    files = [n for n in tracked if n.endswith(".lean")]
    records = [n for n in tracked if n in fixed or
               (n.startswith("vendor/") and Path(n).name in {"LICENSE", "README.md", "NOTICE"})]
    require(len(files) == 3938 and len(records) == 14 and
            manifest(repo, files + records) == INVENTORY, "Unexpected source inventory")
    require((repo / "lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(),
            "Toolchain pins differ")
    config = json.loads((repo / "comparator.json").read_bytes())
    require(config["solution_module"] == "Solution" and config["challenge_module"] == "Challenge"
            and config["theorem_names"] == UPSTREAM and set(config["permitted_axioms"]) == AXIOMS,
            "Unexpected comparator manifest")

    def module(path):
        parts = path.removesuffix(".lean").split("/")
        return ".".join(parts[2:] if parts[0] == "vendor" else parts)

    paths = {module(n): n for n in files}
    require(len(paths) == len(files), "Duplicate module")
    pending, visited, mathlib = ["Solution"], set(), set()
    while pending:
        mod = pending.pop()
        if mod in visited or mod == "Lean.Elab.Tactic.Omega":
            continue
        if mod.startswith("Mathlib."):
            mathlib.add(mod)
            continue
        require(mod != "Challenge" and mod in paths, f"Unexpected import {mod}")
        visited.add(mod)
        text = (repo / paths[mod]).read_text(encoding="utf-8")
        screen(text, mod)
        for line in text.splitlines():
            if line.startswith("public import "):
                match = re.fullmatch(r"public import (?:all )?([\w.]+)(?:\s*--.*)?\s*", line)
                require(match, f"Unexpected public import in {mod}")
                pending.append(match[1])
            require(not line.startswith(("import ", "private import ", "meta import ")),
                    f"Unexpected import syntax in {mod}")
    require(len(visited) == 3727 and len(mathlib) == 416 and
            "Mathlib.Analysis.SpecificLimits.Basic" in mathlib and
            manifest(repo, [paths[n] for n in visited]) == CLOSURE, "Import closure mismatch")
    print("Matched 3,938 Lean files and 14 configuration, license and provenance files.")
    print("Solution reaches 3,727 source modules and 416 direct Mathlib imports. Challenge excluded.")
    return sorted(mathlib)


def generate(repo):
    pairs = []
    for rev, (fc, density) in FC.items():
        base = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{rev}"
        statement = download(base + "/FormalConjectures/ErdosProblems/408.lean", fc)
        defs = download(base + "/FormalConjecturesForMathlib/Data/Set/Density.lean", density)
        pairs.append((statement.decode(), defs.decode()))
    return render(repo, pairs)


def dependencies(repo):
    lock = json.loads((repo / "lake-manifest.json").read_bytes())["packages"]
    require(len(lock) == 9 and any(p["name"] == "mathlib" and p["rev"] == MATHLIB for p in lock),
            "Unexpected Mathlib revision or package count")
    for dep in reversed(lock):
        checkout(repo / ".lake/packages" / dep["name"], dep["url"], dep["rev"])
    return lock


def build(repo, modules, interface):
    lock = dependencies(repo)
    if interface:
        modules = ["Mathlib.Analysis.SpecificLimits.Basic"]
        for file in ("Statement", "Additive"):
            text = (repo / "Erdos408" / f"{file}.lean").read_text(encoding="utf-8")
            modules.extend(re.findall(r"^public import (Mathlib\.[\w.]+)$", text, re.M))
    with tempfile.TemporaryDirectory(dir=repo.parent) as cache:
        os.environ["MATHLIB_CACHE_DIR"] = cache
        retry(lambda: run(repo, "lake", "exe", "cache", "get", *modules))
        del os.environ["MATHLIB_CACHE_DIR"]
    run(repo, "lake", "build", "+Erdos408.Additive" if interface else "+Solution")
    require(not (repo / ".lake/build/lib/lean/Challenge.olean").exists(),
            "The challenge was unexpectedly built")
    check_head(repo, REV)
    for dep in lock:
        check_head(repo / ".lake/packages" / dep["name"], dep["rev"])
    lean_path = run(repo, "lake", "env", "printenv", "LEAN_PATH", capture=True).strip()
    return os.pathsep.join(str((repo / part).resolve()) for part in lean_path.split(os.pathsep) if part)


def final_module(bindings, interface):
    body = bindings + "\n\n" + (ROOT / "Consequences.lean.in").read_text(encoding="utf-8")
    require(re.findall(r"^theorem ([\w.]+)", body, re.M) == CONCLUSIONS,
            "Unexpected final declarations")
    names = ["FC408." + n for n in TESTS + ADAPTER + CONCLUSIONS]
    start = "module\npublic import Bridge408\n"
    if interface:
        # Keep each analytic input visible as a theorem argument. There is no
        # declaration of an analytic theorem or axiom in this mode.
        arguments = {
            "erdos_408.parts.i": ("PartI", NAMES[1]),
            "erdos_408.parts.ii": ("PartII", NAMES[2]),
            "distribution_up_to": ("PartI", NAMES[1]),
            "concentration_up_to": ("PartII", NAMES[2]),
            "single_set": ("Rate", NAMES[0]),
        }
        chunks = body.strip().split("\n\n")
        require(len(chunks) == len(CONCLUSIONS), "Unexpected theorem layout")
        for i, name in enumerate(CONCLUSIONS):
            if name in arguments:
                domain, theorem = arguments[name]
                head = "theorem " + name
                chunks[i] = chunks[i].replace(head + " :", head + f" (h : Erdos408.{domain}) :", 1)
                chunks[i] = chunks[i].replace("Erdos408." + theorem, "h")
        body = "\n\n".join(chunks)
        require(not any(n in body for n in UPSTREAM), "Unbound input in interface")
    else:
        start += "public import Solution\n"
        names = UPSTREAM + names
    code = start + """
@[expose] public section
open Filter
open scoped Topology
namespace FC408

""" + body + "\nend FC408\n\n"
    code += "".join("#print axioms " + n + "\n" for n in names)
    return code, names


def audit(text, names):
    reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         text)
    require([n for n, _ in reports] == names, "Missing, duplicate or unexpected axiom report")
    for n, report in reports:
        deps = {a.strip() for a in report.split(",")} if report else set()
        require(deps <= AXIOMS, f"Unexpected dependency in {n}: {deps}")
        if UPSTREAM[0] in names and n in UPSTREAM + ["FC408." + c for c in CONCLUSIONS]:
            require(deps == AXIOMS, f"Unexpected dependency set in {n}: {deps}")


def controls(folder):
    text = (ROOT / "Controls.lean.in").read_text(encoding="utf-8")
    expected = [str(n) for n, line in enumerate(text.splitlines(), 1) if line.endswith("-- reject")]
    (folder / "Negative.lean").write_text(text, encoding="utf-8")
    result = sp.run([*FLAGS, "Negative.lean"], cwd=folder, text=True,
                    stdout=sp.PIPE, stderr=sp.STDOUT)
    errors = re.findall(r"Negative\.lean:(\d+):\d+: error(?:\([^)]+\))?: (.*)", result.stdout)
    require(result.returncode == 1 and len(errors) == len(expected) == 4 and
            [n for n, msg in errors if msg.lower().startswith("type mismatch")] == expected,
            "Unexpected control diagnostics:\n" + result.stdout)
    print("Rejected four altered statements: no continuity condition, zero tolerance,")
    print("an arbitrary ambient set, and exact equality in place of concentration.")
    (folder / "Hole.lean").write_text("theorem testHole : False := by sorry\n"
                                     "#print axioms testHole\n", encoding="utf-8")
    report = run(folder, "lean", "-j1", "Hole.lean", capture=True)
    require("'testHole' depends on axioms: [sorryAx]" in report, "Missing placeholder report")
    try:
        audit(report, ["testHole"])
    except RuntimeError as err:
        require("Unexpected dependency" in str(err), "Wrong placeholder control failure")
    else:
        raise RuntimeError("Proof placeholder escaped the dependency audit")
    print("Rejected a real sorryAx dependency in an isolated control without creating an olean.")


def verify(folder, path, target, bindings, interface):
    os.environ["LEAN_PATH"] = os.pathsep.join([str(folder), path])
    bridge = (ROOT / "Bridge408.lean").read_text(encoding="utf-8")
    require(re.findall(r"^theorem ([\w.]+)", bridge, re.M) == ADAPTER,
            "Bridge declarations and dependency audit differ")
    code, names = final_module(bindings, interface)
    for name, text in [("Target408", target), ("Bridge408", bridge), ("Verify408", code)]:
        screen(text, name)
        (folder / (name + ".lean")).write_text(text, encoding="utf-8")
        args = [*FLAGS, "-o", name + ".olean", name + ".lean"]
        if name != "Verify408":
            run(folder, *args)
        else:
            result = sp.run(args, cwd=folder, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            print(result.stdout)
            require(result.returncode == 0, "Extracted statements rejected")
            audit(result.stdout, names)
    print("Accepted", len(names), "transitive axiom reports.")
    controls(folder)
    if interface:
        for name in ["Target408", "Bridge408", "Verify408"]:
            run(folder, "leanchecker", "-v", name)
        print("PASS: interface only. The analytic inputs are explicit theorem parameters.")
    else:
        print("Replaying Verify408 and its full import closure from an empty Lean environment.")
        run(folder, "leanchecker", "--fresh", "-v", "Verify408")
        print("PASS: Plasma AI solution, both density questions, fixed-set convergence,")
        print("Pillai, exact level counts, all controls and fresh kernel replay.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--sources", action="store_true", help="authenticate and compare sources only")
    modes.add_argument("--interface", action="store_true",
                       help="check the bridge with explicit analytic hypotheses, skipping Solution")
    args = parser.parse_args()
    os.chdir(ROOT)
    os.environ.update(OMP_NUM_THREADS="1", RAYON_NUM_THREADS="1", MATHLIB_NO_CACHE_ON_UPDATE="1")
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    os.environ.pop("LEAN_PATH", None)
    if not args.sources:
        version = run(ROOT, "lean", "--version", capture=True).strip()
        print(version)
        require("version 4.35.0-rc3," in version and LEAN in version, "Unexpected Lean version")
    storage = ROOT / ".replay"
    storage.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=storage) as temp:
        repo = Path(temp) / "erdos-408"
        checkout(repo, REPO, REV)
        fetch(repo, REGISTERED)
        registry(repo)
        modules = sources(repo)
        target, bindings = generate(repo)
        if args.sources:
            print("PASS: source authentication and declaration comparison only.")
            return
        path = build(repo, modules, args.interface)
        folder = Path(temp) / "verification"
        folder.mkdir()
        verify(folder, path, target, bindings, args.interface)


if __name__ == "__main__":
    main()
