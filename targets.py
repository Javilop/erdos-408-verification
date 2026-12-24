"""Generate Lean declarations from authenticated source text, without importing stubs."""
import re

NAMES = ["normal_order_rate", "erdos_408.parts.i", "erdos_408.parts.ii"]
TESTS = ["f_zero", "f_one", "f_two", "f_two_pow"]
PILLAI = "erdos_408.variants.pillai"


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def snippet(source, head):
    found = re.findall("^" + re.escape(head) + r".*?(?=\n\n)", source, re.M | re.S)
    require(len(found) == 1, "Missing or duplicate declaration " + head)
    return found[0]


def statement(source, name, stub=True):
    text = snippet(source, "theorem " + name + " ")
    if stub:
        require(text.endswith(" := by\n  sorry"), "Unexpected statement layout " + name)
        return text.removesuffix(" := by\n  sorry")
    require(" :=\n" in text, "Unexpected proof layout " + name)
    return text.split(" :=\n", 1)[0]


def references(fc, density):
    return (
        snippet(density, "@[inline]\nnoncomputable abbrev partialDensity "),
        snippet(density, "def HasDensity "),
        snippet(fc, "noncomputable def f "),
        [snippet(fc, "theorem " + name + " ") for name in TESTS],
        [statement(fc, name) for name in [*NAMES[1:], PILLAI]],
    )


def render(repo, pairs):
    def read(name):
        return (repo / name).read_bytes().decode()

    challenge = read("Challenge.lean")
    proof = read("Solution.lean")
    source = read("Erdos408/Statement.lean")
    checked = [references(fc, density) for fc, density in pairs]
    require(len(checked) == 2 and checked[0] == checked[1],
            "Formal Conjectures declarations changed between pinned revisions")
    partial, density, f, tests, targets = checked[0]
    require(snippet(challenge, "noncomputable def f ") == snippet(source, "noncomputable def f ") == f,
            "The totient height definitions differ")
    require(snippet(challenge, "def HasDensity ") == snippet(source, "def HasDensity "),
            "The upstream density definitions differ")
    headers = [statement(challenge, name) for name in NAMES]
    require(headers == [statement(proof, name, False) for name in NAMES],
            "Challenge and Solution theorem headers differ")
    # This line-by-line check isolates the syntax change. Its mathematical
    # justification is the Lean theorem FC408.density_iff.
    for raw, target in zip(headers[1:], targets[:2]):
        changed, count = re.subn(r"HasDensity (\{n : ℕ [^\n]+?\}) ", r"\1.HasDensity ", raw)
        require(count == 1 and changed == target, "Unexpected density statement change")
    print("Matched both Formal Conjectures revisions, four tests, three Challenge headers,")
    print("all upstream definitions and the precise change of density notation in both questions.")
    definitions = "\n\n".join([partial, density])
    test_code = "\n\n".join(tests)
    hypotheses = "\n\n".join(h.replace("theorem " + n + " :", "def " + a + " : Prop :=", 1)
                              for h, n, a in zip(headers, NAMES, ["Rate", "PartI", "PartII"]))
    target = f"""module
public import Erdos408.Additive
public import Mathlib.Analysis.SpecificLimits.Basic

/- Generated for this verification only. Definitions, examples and the two
   statements come from the Formal Conjectures Authors (Apache-2.0).
   The three hypotheses come from Plasma AI's Challenge (Apache-2.0).
   Changes: separate namespaces, no category metadata, definitions of
   propositions in place of statement stubs. No proof stub is imported. -/
@[expose] public section
open Filter
open scoped Topology
namespace Set

{definitions}

end Set
namespace Erdos408

{hypotheses}

end Erdos408
namespace FC408

{f}

{test_code}

end FC408
"""
    # Reuse the literal target signatures, retaining their original binders.
    compiled = "\n\n".join(header + " :=\n  " + rhs for header, rhs in zip(targets, [
        "transfer_i Erdos408.erdos_408.parts.i",
        "transfer_ii Erdos408.erdos_408.parts.ii",
        "_root_.FC408.pillai n hn",
    ]))
    return target, compiled
