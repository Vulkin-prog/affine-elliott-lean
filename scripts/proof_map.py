#!/usr/bin/env python3
"""Link the indexed statements to their declarations and check the links."""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "docs"

# A list of formal endpoints, followed by the point to check in reading them.
INDEX = {
    "Theorem 1.1": ("simultaneous_inverse height_bound interval_inverse inverse_tracks",
        "Primitive conductors, separate marks, all moments through degree k−1, then individual heights. One list of fits also tracks the distances at every prime cutoff."),
    "Corollary 1.2": ("varying_functions varying_primitive varying_cutoff asymptotic_elliott kmt_elliott prefix_tracks adaptive uniform_varying criterion",
        "The original fixed-A bound, the extension uniform in A, and the [exact criterion](cutoffs.md) for varying the prime cutoff. The weight may have a fixed period. Includes the cutoff of Tao (2015) and Conjecture 2.12 of Klurman–Mangerel–Teräväinen."),
    "Corollary 1.3": ("elliott_ordinary elliott_log corrected_elliott strong_iff_conductor",
        "A single fixed strongly nonpretentious site. The other sites may vary even in the harmonic windows. Equivalent test with bounded conductor and unbounded level."),
    "Theorem 1.4": ("separate_observations product_failure inverse_square_failure independent_cutoffs",
        "One arbitrarily slow threshold is allowed. Two independently varying cutoffs up to (log N)^A admit a discrepancy of at least 1/max(1,A)^2 − ε with both means small."),
    "Proposition 2.1": ("one_array finite_array_inverse robust_array_inverse",
        "The tuple of shifts is injective. An arbitrary subset specifies the conjugations."),
    "Proposition 2.2": ("distinguished_sampling",
        "Only the distinguished site must be separated from the rest. The proof uses finite samples."),
    "Lemma 3.1": ("prime_sums",
        "Includes the principal-character integral. Both endpoint conventions are admitted."),
    "Lemma 3.2": ("subtraction_estimate",
        "Subtraction leaves exact prime dilations. The power in the twisted means is uniform in the character and height ranges."),
    "Theorem 4.1": ("missing_candidate asymptotic_formula standard_formula",
        "Absence of a candidate and evaluation for supplied candidates are separate statements."),
    "Lemma 5.1": ("conductor_bound all_conductors",
        "A finite mean first bounds one conductor. The local argument bounds the whole list."),
    "Corollary 6.1": ("poisson_dirichlet_residue poisson_dirichlet",
        "The prime-factor lists include multiplicities. The result includes every fixed residue class."),
    "Theorem 6.2": ("local_of_separated local_elliott local_observations local_replacement",
        "The word and Gowers tests are treated together, followed by the three applications."),
    "Theorem 7.1": ("gowers_inverse global_model global_sharp",
        "Joint fit, progression detection, replacement and the matching height example."),
    "Theorem 7.2": ("local_inverse profile_supplied profile_limit local_sharp rate centred_rate",
        "Local heights and the averaged profile, including varying choices of interval and the matching scale. The last two entries give quantitative estimates for the full Haar cube."),
    "Corollary 7.3": ("polynomial_inverse",
        "Includes localization of polynomial coefficients and detection on a progression."),
    "Corollary 7.4": ("polynomial_supplied polynomial_profile",
        "The local polynomial supremum is compared with its real and periodic factors."),
    "Theorem 8.1": ("free_inverse free_replacement free_formula free_gowers free_polynomial",
        "One distinguished threshold can diverge at any rate. Reindex the forms to put it first."),
    "Lemma 8.2": ("katai_cube",
        "Two different primes outside a prescribed initial range. The norm of the reduced row is taken on a fixed dilate."),
    "Lemma 8.3": ("fh_disk",
        "A fixed-prime hypothesis for disk-valued rows suffices. The class modulus has a uniform bound."),
    "Proposition 8.4": ("single_site",
        "Gowers detection and approximation by any bounded fit, for a single divergent cutoff."),
    "Corollary 8.5": ("local_neighbors fixed_neighbors",
        "Includes both the varying neighbours and their fixed special case."),
    "Theorem 9.1": ("class_inverse class_replacement multi_observation multi_formula multi_inverse",
        "One slow threshold per parallel class. The nonvanishing input is needed in this route only for nonsingleton classes."),
    "Theorem 10.1": ("local_array local_malcev",
        "Joint supremum over subintervals and nilsequences, plus the Gowers estimate. The second proof also allows arbitrary bounded-degree logarithms in Mal’cev coordinates."),
    "Lemma 10.2": ("terminal_real uniform_real finite_real terminal_malcev uniform_malcev finite_malcev terminal_power finite_power uniform_power terminal_stretched finite_terminal uniform_terminal polynomial_selection power_of_common terminal_budget terminal_commutative terminal_small terminal_polynomial",
        "Power saving for the Mal’cev class with arbitrary polynomial logarithmic coordinates, including varying noncommutative geometry. The main version allows real band starts and lengths. The exponents are uniform over the arrays for fixed auxiliary parameters."),
    "Lemma 11.1": ("exterior_means",
        "For the actual limit laws the simultaneous zero version of the exterior means works."),
    "Lemma 11.2": ("recovery recovery_band",
        "The zero version gives a singleton dictionary. The second declaration checks the half-open prime band."),
    "Lemma 11.3": ("marked_law marked_malcev",
        "The weighted integral uses the actual prime mark. The prime scale ranges over sufficiently large integers. The second proof gives integrability for the Mal’cev supremum."),
}

def read(path):
    return json.loads((DOC / path).read_text())

def generate():
    rows = read("statements.json")
    checked = read("library-axioms.json")
    closed = read("registration-axioms.json")["axioms"]
    if list(INDEX) != [row["number"] for row in rows]:
        raise ValueError("The statement order changed")
    output = [
        "# Proof map for the first edition", "",
        "The [source index](concordance.md) fixes the numbering and the [research log](findings.md) gives the proof changes. All 27 numbered results have proofs at the indicated scope, including all nine theorems. For Lemma 10.2 see the [coordinate formulation](findings.md#from-malcev-coordinates-to-the-filtered-bound) and the [passage to real parameters](findings.md#real-band-starts-and-lengths). The proofs of Theorem 10.1 and the corrected Elliott conjecture do not require that power.", "",
        "The declaration links lead to the statements in the main library. **Closed** links lead to the specialization with the Dirichlet nonvanishing input discharged. The other links give results without that additional input. For the precise hypotheses, see the linked types, including the ordinary mathematical premises. The two axiom inventories are [library](library-axioms.json) and [composition](registration-axioms.json).", "",
        "| Source | Page | Lean entry points | Scope |",
        "|---|---:|---|---|",
    ]
    main = ROOT / 'ElliottUnconditional.lean'
    extensions = ROOT / 'ElliottExtensions.lean'
    for row in rows:
        title = row["number"]
        decls, comment = INDEX[title]
        items = []
        for name in decls.split():
            hits = [(key, v) for key, v in checked.items() if key.endswith('.'+name)
                    and v["kind"] in {"theorem", "lemma"}]
            if len(hits) != 1:
                raise ValueError((name, hits))
            key, record = hits[0]
            file = record["file"]
            src = (ROOT / file).read_text()
            m = re.search(r"^(?:theorem|lemma) "+name+r"\b", src, re.M)
            line = src[:m.start()].count('\n')+1
            ref = key.removeprefix('AffineElliott.')
            item = f"[`{ref}`](../{file}#L{line})"
            long = name + '_unconditional'
            if 'AffineElliott.' + long not in closed:
                long = ref + '_unconditional'
            if 'AffineElliott.' + long in closed:
                pattern = re.compile(r"^theorem (?:AffineElliott\.)?" + re.escape(long) + r"\b", re.M)
                matches = [(path, text, hit.start()) for path in (main, extensions)
                           for text in [path.read_text()] for hit in pattern.finditer(text)]
                if len(matches) != 1:
                    raise ValueError("Expected one specialization for " + key)
                link, aux, at = matches[0]
                ln = aux[:at].count('\n')+1
                item += f" ([Closed](../{link.relative_to(ROOT)}#L{ln}))"
            elif re.search(r'DirichletLNonvanishing|FreeAssumption|\(hG : Input ',src[m.start():].split(' :=',1)[0]):
                raise ValueError("Missing specialization for "+key)
            items.append(item)
        output.append(f"| {title} | {row['page']} | {' • '.join(items)} | {comment} |")
    return "\n".join(output)+"\n"

if __name__ == "__main__":
    out = DOC/"proof-map.md"
    data = generate()
    if sys.argv[1:] == ["--check"]:
        if out.read_text() != data:
            sys.exit("Regenerate docs/proof-map.md")
        print("Verified links for", len(INDEX), "numbered statements")
    else:
        out.write_text(data)
