/-
**Facts the peer muxes' proofs use of the narrowed mux dispatch** (#99 boot7/mux, 2026-12-20). Lean-first. A defs
module: Go's `404` body is short (`notFoundBody_len`), and Go's mux does not redirect `/members/hashkv` when no
`/members/hashkv/` is registered (`muxRedirects_hkv`), so the mux axiom's `307` clause (`mux_handlerOk_spec`, narrowed
to `muxRedirects` since #99 gate (B3)) admits none there.

(#99 gate, 2026-12-20) The named law `muxRedirectNarrow.law` (the axiom's statement at the literal record), its
`muxRedirectNarrow_law_holds`, and `mux_handlerOk_specE`/`mux_handlerOk_either` (the spec with the `307` clause
conditional on the law) are deleted: the narrowing is the trusted text itself, so the proofs use `mux_handlerOk_ok`, and
raft's protocol's length clause at `/members/hashkv` is unconditional (`raftRespOk`).
-/
module

public import Proof.net.http.AxiomsCore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

section narrow
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Go's `404` body is short. -/
theorem notFoundBody_len : notFoundBody.length < 2 ^ 60 := by
  unfold notFoundBody; decide

/-- `muxRedirects` is false at `/members/hashkv` for a pattern list without `/members/hashkv/`: the path is clean and
its trailing-slash form is no pattern. -/
theorem muxRedirects_hkv (pats : List GoString) (R : HReq) (hp : R.path = go!"/members/hashkv")
    (hn : go!"/members/hashkv/" ∉ pats) : muxRedirects pats R = false := by
  unfold muxRedirects slashRedir
  rw [hp]
  have h1 : pats.contains (go!"/members/hashkv" ++ [W8 47]) = false := by
    rw [show go!"/members/hashkv" ++ [W8 47] = go!"/members/hashkv/" by decide]
    cases h : pats.contains go!"/members/hashkv/" with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp h) hn
  have h2 : cleanPath go!"/members/hashkv" = true := by
    unfold cleanPath
    rw [show (List.drop 1 go!"/members/hashkv").splitOn (W8 47) = [go!"members", go!"hashkv"] by
      simp only [List.drop, List.splitOn_eq_splitOnP, List.splitOnP_eq_splitOnPPrepend,
        List.splitOnPPrepend_cons_eq_ite, List.splitOnPPrepend_nil]
      decide]
    decide
  simp only [h1, h2, Bool.not_true, Bool.and_false, Bool.or_false]

end narrow

end http
end EtcdGrove
end Perennial

end
