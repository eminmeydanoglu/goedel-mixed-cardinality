# Mixed cardinalities in Gödel’s Theorem IV

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24946227.svg)](https://doi.org/10.5281/zenodo.24946227)

Does Theorem IV follow with finitely many individuals and infinitely many worlds? Benzmüller asks this in §4.1 of *Demodalising Gödel’s God?* Footnote 25 identifies the finite theorem in the ancillary Isabelle session. IV says that every world accesses a world with an actual individual bearing all its positive properties. [Article](https://doi.org/10.1007/s11787-026-00432-7) · [Versioned source](https://arxiv.org/abs/2608.07578v4)

* **The five premises of `Th4_finite`** admit a countermodel with one individual, countably many worlds, universal accessibility and a constant actual domain. Section 3 gives a **paper proof in ZF**. Under full-intension semantics, for fixed nonempty world set W and fixed finite nonempty individual set D, a countermodel exists exactly when W carries a free ultrafilter.
* **Restoring Ax3 with symmetry** makes accessibility identity and every actual domain inhabited, before any Godlike bearer is established. Under full intensions the models correspond precisely to ultrafilter families on local actual domains. A principal local ultrafilter gives a unique bearer. Every finite actual domain therefore has one, even when the possible individual type is infinite.

## Verification

From this directory, with Isabelle2025-2 on the path, run

```sh
isabelle build -D . -v
```

| Result | Theory | Checked statements |
| --- | --- | --- |
| S5, constant domains and the five premises | `MixedCard_Countermodel` | `R_symm`, `R_refl`, `R_trans`, `const_dom`, `Ax1`, `Ax2a`, `Ax2b`, `Ax4` |
| Point essence, empty NE, failure of Ax3 and IV at every world | same | `point_ess`, `NE_empty`, `Ax3_fails`, `noG`, `Th4_fails` |
| World projection from a failure with finite actual successor domains (HOL) | `MixedCard_Ax3Collapse` | `pairs_ultrafilter`, `projected_free_ultrafilter` |
| Possible exemplification, positive top, point essence, NE equivalence | `MixedCard_Ax3Collapse` | `T1gen`, `P_universal`, `point_ess`, `NE_char` |
| Terminal successors in K, identity and inhabited domains in KB, modal collapse | same | `serial_and_terminal`, `R_identity`, `actual_nonempty`, `MC_imp`, `MC_iff` |
| Uniqueness from complement decision, finite actual domains and finite individual type | same | `G_unique`, `exists_unique_G_finite_actual`, `Th4_finite_actual`, `Th4_finite_e` |
| IV in K with finite terminal domains or finite individual type | same | `Th4_base_K`, `Th4_base_K_finite_e` |
| Local classification and reconstruction on arbitrary nonempty types | same | `classification_forward`; in `isolated_family`, `family_Ax1`, `family_Ax2a`, `family_Ax2b`, `family_Ax3`, `family_Ax4`, `family_B`, `family_NE`, `family_G`, `family_recovers` |
| Reconstructed axioms in the original HOML vocabulary | same | `reconstruction_Ax1`, `reconstruction_Ax2a`, `reconstruction_Ax2b`, `reconstruction_Ax3`, `reconstruction_Ax4`, `reconstruction_B` |
| Two-world asymmetric model | `MixedCard_BaseK` | `Ax1`, `Ax2a`, `Ax2b`, `Ax3`, `Ax4`, `B_fails`, `identity_fails`, `Th4` |

The abstract theory imports only `HOML` and `BaseDefs`. Its assumptions are local. In particular the forward classification already follows without Ax2b, which identity accessibility validates automatically. The concrete theories assign carriers to both sorts and interpret the primitive constants explicitly. All claims in the three new theories have completed proofs. The unmodified upstream `HOML` includes four Nitpick model-finding commands ending in `oops`; these introduce no theorems.

## Scope & Foundational Boundary

Isabelle/HOL includes `Hilbert_Choice`, and `HOL-Nonstandard_Analysis.Free_Ultrafilter` obtains the free ultrafilter via Zorn’s lemma. Section 3 of the paper gives the choice-free ZF proof of the prescribed-W biconditional for the modal signature. The explicit projection also has a HOL proof from Ax1, Ax2a, Ax2b and Ax4, with finite actual domains at the successors of the failure world. The ZF proof uses full powersets and establishes both directions on prescribed carriers. The HOL point essence is a lambda term and remains available in Henkin interpretations of the embedding. Section 5 gives the scope of the machine verification. [Paper (PDF)](paper/mixed-cardinality-theorem-iv.pdf) · [LaTeX source](paper/mixed-cardinality-theorem-iv.tex)

To typeset the paper from `paper/`, run `pdflatex mixed-cardinality-theorem-iv`, `bibtex mixed-cardinality-theorem-iv`, then `pdflatex mixed-cardinality-theorem-iv` twice. OpenAI tools assisted with literature comparisons, proof exploration, and Isabelle formalization; Anthropic Claude conducted an independent audit of the mathematics, formalization, and an earlier manuscript draft; Google Gemini assisted with drafting and typesetting the manuscript. The formal session and the paper proofs can be verified independently.

## Provenance

Christoph Benzmüller’s `HOML.thy`, `BaseDefs.thy` and `LICENSE` are byte-for-byte copies from `anc/GoedelUltrafilterNote/` in arXiv:2608.07578v4. The concrete theories adapt the companion archive’s embedding and the world-trace model transposes its `Th4Underivability` construction. The paper uses the supplied Birkhäuser class. [Source archive](https://arxiv.org/src/2608.07578v4) · [License and attribution](LICENSE)

| Upstream file | SHA-256 |
| --- | --- |
| `HOML.thy` | `7fe2c964741f8feb1c8d1d6c28862ea98f7fb0a9ae450b6b0155d653ecb14f62` |
| `BaseDefs.thy` | `1cab696c2a66a30d000acfe0f9cd655bf60621c3ac827442d567b314d8732330` |
| `LICENSE` | `df6e0cc18f2bd302b9b113221f5db979d9b892af6e211fd1518eb6c68d4d989e` |
