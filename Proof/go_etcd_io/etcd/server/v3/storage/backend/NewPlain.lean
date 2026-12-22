/-
(G1 (β), 2026-11-29) **`New` in the plain mode**, a corollary of the one `New.spec` (generic in the backend's
mode) at `.plain`, for the plain callers (mvccfull's `runner.openBackend`). A defs-tier module: a lemma over the
spec, which a proof may import.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.New

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- (G1 (β)) **`New` in the plain mode**: `New.spec` at `.plain`, its pre the file at the path (`fileHolds`), its
post `newPostK` (the corollary the plain callers use). -/
theorem backend.New.spec_plain (h : backend.New.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : BackendConfig) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗ fileHolds cfg.Path' D ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOk P W Pk cfg.Hooks' ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ γ : BNames, hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ) ∗ threadTok }}
    (App (Val (@! New)) (Val #cfg))
  {{ (r : val), RET r;
      (∃ (b : Loc) (γ : BNames),
        ⌜r = #(interface.mkOk (go.GoType.PointerType backend.ty) #b)⌝ ∗ newPostK γ P W Pk K b D ∗
          hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗ bPath γ.db cfg.Path' ∗ threadTok) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }} := by
  have h' := h cfg P D W Pk K .plain (fun _ => iprop(True)) (fun _ => iprop(True))
    (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
  simp only [newFileM, newOutM, BModeF.at, BMode.tagOf] at h'
  iintro %Φ ⟨Hpk, Hzl, Hf, Hc, Hh, Hv, Hmk, Ht⟩ HΦ
  iapply h' $$ [Hpk Hzl Hf Hc Hh Hv Hmk Ht]
  · iframe Hpk Hzl Hf Hc Hh Hv Ht
    iapply fresh_R P D W Pk K (fun (_ : Fs.Ino) => (.plain : BMode HasLC.hasLC GF))
    iapply fresh_hkc P D W Pk K (fun (_ : Fs.Ino) γ => kbIcM P W Pk (.plain : BMode HasLC.hasLC GF) γ)
    iintro %i0 %γ Hin
    imod Hmk $$ %γ Hin with ⟨HW, HPk, HK⟩
    imodintro
    iframe HW HPk HK
    simp only [kbIcM]
    itrivial
  inext
  iintro %r Hr
  iapply HΦ
  icases Hr with (⟨%b, %γ, %i0, %Hr, Hp, Hh, Hbf, Ht, Hbp, -⟩ | Hbad)
  · ileft
    iexists b, γ
    iframe Hh Hbf Hbp Ht
    isplitr
    · ipureintro; exact Hr
    rw [newPostK_eq]
    iexact Hp
  · iright; iexact Hbad


end proof

end EtcdGrove
end Perennial
