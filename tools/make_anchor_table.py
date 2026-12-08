#!/usr/bin/env python3
"""Generate graph/anchor-table.md (frozen anchors used as graph nodes) from frozen-anchor-manifest.json.

Usage: python3 -I tools/make_anchor_table.py   (orchestrator only)

Theorem anchors are the graph roots; a selection of source-facing definition anchors are `KIND: definition` graph nodes
(ID `def:<Lean name>`). Each row gives the identity fields extractors copy verbatim and the owning slice.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NS = "LQGMetricKPZ."

# Lean theorem name -> (graph node id, owning slice, source item)
THEOREMS = {
    'thm_1_6_ldp': ('thm:1.6.ldp', 'A', 'Thm 1.6, LDP'),
    'thm_1_6_sdp': ('thm:1.6.sdp', 'A', 'Thm 1.6, SDP'),
    'prop_1_5': ('prop:1.5', 'A', 'Prop 1.5 (= BGW26a Thm 1.6)'),
    'prop_1_7_i': ('prop:1.7.i', 'A', 'Prop 1.7(i)'),
    'prop_1_7_ii': ('prop:1.7.ii', 'A', 'Prop 1.7(ii)'),
    'prop_1_7_iii': ('prop:1.7.iii', 'A', 'Prop 1.7(iii)'),
    'prop_1_7_iv': ('prop:1.7.iv', 'A', 'Prop 1.7(iv)'),
    'thm_1_9_va': ('thm:1.9.va', 'A', 'Thm 1.9(va), (1.14)-(1.17)'),
    'thm_1_9_vb': ('thm:1.9.vb', 'A', 'Thm 1.9(vb), (1.18)-(1.21)'),
    'thm_1_9_vb_centered': ('thm:1.9.vb_centered', 'A', 'Thm 1.9(vb), last sentence (centered)'),
    'def_1_10_wellDefined': ('def:1.10.wd', 'A', 'Def 1.10 well-defined'),
    'def_1_10_prob': ('def:1.10.prob', 'A', 'Def 1.10 probability law'),
    'cor_1_11': ('cor:1.11', 'A', 'Cor 1.11'),
    'cor_1_12': ('cor:1.12', 'A', 'Cor 1.12'),
    'cor_1_13': ('cor:1.13', 'A', 'Cor 1.13'),
    'prop_1_14': ('prop:1.14', 'A', 'Prop 1.14'),
    'example_triangulation': ('ex:1.4.triangulation', 'A', '§1.4 uniform bipolar triangulations'),
    'example_baxter': ('ex:1.4.baxter', 'A', '§1.4 Baxter permutations / plane bipolar orientations'),
    'example_kangulation': ('ex:1.4.kangulation', 'A', '§1.4 k-angulations'),
    'example_schnyder': ('ex:1.4.schnyder', 'A', '§1.4 Schnyder woods'),
    'example_strong_baxter': ('ex:1.4.strong_baxter', 'A', '§1.4 strong Baxter permutations'),
    'example_poset_edges': ('ex:1.4.poset_edges', 'A', '§1.4 posets / edges'),
    'example_poset_vertices': ('ex:1.4.poset_vertices', 'A', '§1.4 posets / vertices'),
    'prop_2_1': ('prop:2.1', 'A', 'Prop 2.1'),
    'prop_2_3': ('prop:2.3', 'A', 'Prop 2.3'),
    'lemma_3_5': ('lem:3.5', 'A', 'Lemma 3.5'),
    'prop_4_2_exists_y': ('prop:4.2.exists_y', 'B', 'Prop 4.2, existence of Y'),
    'prop_4_2_exists_z': ('prop:4.2.exists_z', 'B', 'Prop 4.2, existence of Y_{-1}'),
    'prop_4_2_i': ('prop:4.2.i', 'B', 'Prop 4.2(i)'),
    'prop_4_2_ii': ('prop:4.2.ii', 'B', 'Prop 4.2(ii)'),
    'prop_4_2_iii': ('prop:4.2.iii', 'B', 'Prop 4.2(iii)'),
    'prop_4_2_iv': ('prop:4.2.iv', 'B', 'Prop 4.2(iv)'),
    'prop_4_2_v': ('prop:4.2.v', 'B', 'Prop 4.2(v)'),
    'prop_4_2_law_z': ('prop:4.2.law_z', 'B', 'Prop 4.2, Y_{-1} =d Y'),
    'prop_4_3_ldp': ('prop:4.3.ldp', 'B', 'Prop 4.3, LDP'),
    'prop_4_3_sdp': ('prop:4.3.sdp', 'B', 'Prop 4.3, SDP'),
    'prop_4_5': ('prop:4.5', 'B', 'Prop 4.5'),
    'prop_4_6': ('prop:4.6', 'B', 'Prop 4.6'),
    'prop_4_7': ('prop:4.7', 'B', 'Prop 4.7'),
    'cor_4_8': ('cor:4.8', 'B', 'Cor 4.8'),
    'prop_5_7_extension': ('prop:5.7.a', 'C', 'Prop 5.7(a)'),
    'prop_5_7_gradient': ('prop:5.7.b', 'C', 'Prop 5.7(b)'),
    'lemma_7_1_integrable': ('lem:7.1.integrable', 'E', 'Lemma 7.1, (7.4)'),
    'def_7_2_wellDefined': ('def:7.2.wd', 'E', 'Def 7.2 well-defined'),
    'def_7_2_prob': ('def:7.2.prob', 'E', 'Def 7.2 probability law'),
    'cor_7_3': ('cor:7.3', 'E', 'Cor 7.3'),
    'lemma_8_1': ('lem:8.1', 'E', 'Lemma 8.1'),
    'lemma_8_2': ('lem:8.2', 'E', 'Lemma 8.2'),
}
# Lean definition name -> (owning slice, source item); instances are not graph nodes
DEFINITIONS = {
    'rhoOfGamma': ('A', '§1–§3 definition'),
    'gammaOf': ('A', '§1–§3 definition'),
    'dL': ('A', '§1–§3 definition'),
    'dS': ('A', '§1–§3 definition'),
    'skL': ('A', '§1–§3 definition'),
    'skS': ('A', '§1–§3 definition'),
    'stableExponent': ('A', '§1–§3 definition'),
    'LevyPartitionLaw': ('A', '§1–§3 definition'),
    'IsStrictStableLaw': ('A', '§1–§3 definition'),
    'IsNegStableSubordinatorLaw': ('A', '§1–§3 definition'),
    'IsSpectrallyPositiveStableLaw': ('A', '§1–§3 definition'),
    'busemannScalingPath': ('A', '§1–§3 definition'),
    'laplacePsi': ('A', '§1–§3 definition'),
    'laplacePhi': ('A', '§1–§3 definition'),
    'FacesIn': ('A', '§1–§3 definition'),
    'weightRepJ': ('A', '§1–§3 definition'),
    'MRight': ('A', '§1–§3 definition'),
    'leftTiltedMass': ('A', '§1–§3 definition'),
    'leftTiltedTotal': ('A', '§1–§3 definition'),
    'leftTiltedLaw': ('A', '§1–§3 definition'),
    'StageVtx': ('A', '§1–§3 definition'),
    'instQuiverStageVtx': ('A', '§1–§3 definition'),
    'IsLowerBdyVtx': ('A', '§1–§3 definition'),
    'IsUpperBdyVtx': ('A', '§1–§3 definition'),
    'HasOutEdge': ('A', '§1–§3 definition'),
    'HasInEdge': ('A', '§1–§3 definition'),
    'IsLRHeadVtx': ('A', '§1–§3 definition'),
    'IsRightBdyVtx': ('A', '§1–§3 definition'),
    'DiagWeights': ('A', '§1–§3 definition'),
    'DiagWeights.c': ('A', '§1–§3 definition'),
    'DiagWeights.nuMass': ('A', '§1–§3 definition'),
    'DiagWeights.nu': ('A', '§1–§3 definition'),
    'DiagWeights.lawZ': ('A', '§1–§3 definition'),
    'DiagWeights.sigmaL': ('A', '§1–§3 definition'),
    'diamL': ('A', '§1–§3 definition'),
    'diamS': ('A', '§1–§3 definition'),
    'maxDrawup': ('A', '§1–§3 definition'),
    'charFunG': ('B', '§4 definition'),
    'charFunH': ('B', '§4 definition'),
    'tauNeg': ('B', '§4 definition'),
    'EEvent': ('B', '§4 definition'),
    'halfDiskOpen': ('C', 'Prop 5.7 domain'),
    'halfDiskPunctured': ('C', 'Prop 5.7 domain'),
    'drawupMax': ('E', 'Lemma 8.2 D_n'),
    'MRightMarked': ('E', 'Def 7.2'),
    'uJump': ('E', 'Def 7.2'),
    'uTiltedMass': ('E', 'Def 7.2'),
    'uTiltedTotal': ('E', 'Def 7.2'),
    'uTiltedLaw': ('E', 'Def 7.2'),
}

def main() -> None:
    man = json.loads((ROOT / "frozen-anchor-manifest.json").read_text(encoding="utf-8"))
    by = {a["export"].removeprefix(NS): a for a in man["anchors"]}
    missing = [n for n in list(THEOREMS) + list(DEFINITIONS) if n not in by]
    if missing:
        raise SystemExit(f"not in manifest: {missing}")
    rows = []
    for n, (nid, sl, item) in THEOREMS.items():
        rows.append((nid, "theorem", sl, item, by[n]))
    for n, (sl, item) in DEFINITIONS.items():
        nid = "def:" + n.replace("'", "_prime").replace("?", "_opt").replace("!", "_bang")
        rows.append((nid, "definition", sl, item, by[n]))
    md = ["# Frozen anchors in the graph (generated by tools/make_anchor_table.py from frozen-anchor-manifest.json)", "",
          "Copy these identity fields exactly into the node you own (FROZEN_FILE = path, FROZEN_DECL = export, "
          "FROZEN_ANCHOR_ID = manifest id, FROZEN_ABI_SHA256 = abi, CONTRACT_ID / CONTRACT_VERSION = contract). Theorem "
          "anchors are the graph roots; the definition anchors listed are `KIND: definition` nodes. Other source "
          "definitions are ordinary nodes with `-` in every FROZEN_* field.", "",
          "| node | kind | slice | source item | manifest id | FROZEN_FILE | FROZEN_DECL | FROZEN_ABI_SHA256 | contract | range |",
          "|---|---|---|---|---|---|---|---|---|---|"]
    for nid, kind, sl, item, a in rows:
        md.append(f"| `{nid}` | {kind} | {sl} | {item} | `{a['id']}` | `{a['path']}` | `{a['export']}` | "
                  f"`{a['abi_sha256']}` | `{a['contract']['id']}` v{a['contract']['version']} | {a['source']['range']} |")
    (ROOT / "graph/anchor-table.md").write_text("\n".join(md) + "\n", encoding="utf-8")
    (ROOT / "graph/anchors.json").write_text(json.dumps([r[0] for r in rows], indent=1) + "\n", encoding="utf-8")
    print(len(THEOREMS), "theorem roots;", len(DEFINITIONS), "definition anchors")


if __name__ == "__main__":
    main()
