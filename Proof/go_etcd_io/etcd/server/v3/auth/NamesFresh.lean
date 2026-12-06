/-
**A member's fresh auth names, sealed** (the one-spec plan's M1, `notes/etcd-one-spec-plan.md` §2.6; agent OS-M1a,
2026-12-06). Lean-first (no Rocq counterpart).

`namesFresh on γa`: with auth on, the fresh authorities `NewServer` takes for the auth names `γa` (the issued tokens'
authority, the issue rights' empty authority, the boot authorities `authBootFresh`, and the readiness cell's whole
authority at `0`: the resources of etcdserver's `srvAuthNamesFresh` and of the distributed `authNamesFreshD`); with
auth off, nothing. Sealed (`@[no_expose]`): a client allocates it (`namesFresh_alloc`) and the server's proof
opens it (`namesFresh_on_iff`, `namesFresh_off`).

A module of its own beside `Boot.lean` (not in it) so that `Boot.lean`'s importers do not rebuild until the
migration's users (M4) take it; then etcdserver's `srvAuthNamesFresh` and dist's `authNamesFreshD` are deleted (M5).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Boot

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

section ghost
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- **A member's fresh auth names** (§2.6; see the file header). -/
@[no_expose] def namesFresh (on : Bool) (γa : AuthNames) : IProp GF :=
  if on then
    iprop((tokAuth γa.tok γa.fresh ∅ ∗ ghostMapAuth γa.fresh 1 (∅ : GMap GoString Unit) ∗ authBootFresh γa) ∗
      monoNatAuthOwn γa.rdy 1 0)
  else iprop(True)

/-- With auth on, the fresh authorities (what `NewServer`'s proof takes). -/
theorem namesFresh_on_iff (γa : AuthNames) :
    namesFresh (GF := GF) true γa ⊣⊢
      iprop((tokAuth γa.tok γa.fresh ∅ ∗ ghostMapAuth γa.fresh 1 (∅ : GMap GoString Unit) ∗ authBootFresh γa) ∗
        monoNatAuthOwn γa.rdy 1 0) := by
  unfold namesFresh; exact .rfl

/-- With auth off, nothing. -/
theorem namesFresh_off (γa : AuthNames) : ⊢ namesFresh (GF := GF) false γa := by
  unfold namesFresh
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact true_intro

/-- **Fresh auth names, allocated** (§2.6's `namesFresh_alloc`; the proof of etcdserver's
`srvAuthNamesFresh_alloc`). -/
theorem namesFresh_alloc (on : Bool) : ⊢ |==> ∃ γa : AuthNames, namesFresh (GF := GF) on γa := by
  unfold namesFresh authBootFresh
  iintro
  imod (ghost_map_alloc_empty (GF := GF) (K := GoString) (V := Unit)) with ⟨%γf, Hf⟩
  imod (tokAlloc (GF := GF) γf) with ⟨%γt, Ht⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γy, Hy, -⟩
  imod (authHist_alloc (GF := GF) γt γf γy [bootState] bootState
      [bootState, bump bootState]
      (fun st hs => by simp at hs; subst hs; exact bootState_permKeysOk))
    with ⟨%γa, %Hn, Hh, Hc1, Hc2, Hp, Hfen, Hfca, Hr, Hcap, -, Hbk, Hsucc, Hrdt⟩
  obtain ⟨ht, hf, hy⟩ := Hn
  imodintro
  iexists γa
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; trivial
  simp only [↓reduceIte]
  rw [ht, hf, hy]
  iframe Ht Hf Hy Hp Hfen Hfca Hcap Hbk Hsucc Hrdt
  isplitl [Hh Hr]
  · iunfold authHist at Hh
    icases Hh with ⟨Hh, -⟩
    iapply (authHist_full γa [bootState]).2
    iframe Hh Hr
  · iunfold authCurHalf at Hc1 Hc2
    iapply (ghostVar_split_half γa.cur 1 bootState).2
    iframe Hc1 Hc2

end ghost

end auth
end EtcdGrove
end Perennial

end
