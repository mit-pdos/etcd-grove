/- Lean-first (no Rocq counterpart).

**`bootLeft.dbInit.law` proved** (#85 item A4, route R2, ledger 2026-12-10): `bootstrapBackend(cfg, false)` over an
interrupted bbolt `init`'s leftover at the backend's path (`bootLeft.dbInitAt`) is the plain first start at the empty
data. bbolt's caller-mode `Open` takes the leftover (`Open.spec`'s holder `caller`, its arm `bbolt.fileLeft`, whose
text is `bootLeft.dbInitArms`'s: `dbInitArms_fileLeft`) and initializes it again (`needsInit`, bbolt `8ca0aa7`
`db.go:823-866`; `TestOpen_InterruptedInit`), and the backend's plain constructor passes it through
(`backend.newFileM … .plain = backend.fileHoldsL`). So `bootstrapBackend.specFirstGen` at the plain mode gives the law
(`bootLeft.backend_of_specL`, `bootLeft.backend_of_spec` over `fileHoldsL`), at `D0 := ∅`, with `fileutil.Exist`
answering by `bootstrapBackend.existNamed.law` (the leftover is a file at the name). Defs tier: the callees' specs are
hypotheses.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistNamed

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section eq
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- `bootLeft.dbInitArms` is bbolt's `fileLeft` (the same text). -/
theorem bootLeft.dbInitArms_fileLeft (i : Fs.Ino) :
    bootLeft.dbInitArms (GF := GF) i = bbolt.fileLeft i := by
  unfold bootLeft.dbInitArms bbolt.fileLeft; rfl

end eq

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open backend in
/-- **`bootLeft.backend.law` from `bootstrapBackend.specFirstGen` at the plain mode, over the plain constructor's file
`fileHoldsL`** (`bootLeft.backend_of_spec`, whose `hOpen` gives `fileHolds`, with the leftover's arm): an open's input
`Fx` on which `fileutil.Exist` answers, whose data is a first start's pre-image, and which gives `fileHoldsL path D0`
(`newFileM … .plain`). -/
theorem bootLeft.backend_of_specL (h : bootstrapBackend.specFirstGen (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) (Fx : IProp GF) (D0 : backend.Data) (xb : Prop)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk)
    (hEx : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }})
    (hPre : bkImage.bkPreImage D0)
    (hOpen : Fx ⊢ backend.fileHoldsL (config.backendPathOf cfg.DataDir') D0) :
    bootLeft.backend.law cfg N cl Lk Ir Fx := by
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, HFx, HLB, HIr⟩ HΦ
  wp_apply (h cfg N cl Lk Ir Fx .plain D0
      (fun _ => iprop(True)) (fun _ => iprop(True)) xb h1 h2 h3 h4 hEx)
    $$ [Hfg HFx HLB HIr] as %bkl %err Hr
  · try dsimp only
    iframe Hfg HFx HLB HIr
    try iframe #
    isplitr
    · ipureintro; exact hPre
    isplitr
    · iintro Hf %P %W %Pk
      simp only [backend.newFileM]
      iapply hOpen $$ Hf
    iintro !> %_
    iunfold bootIcLaw
    iintro !> %_ %_ %_ %_ %_
    simp only [BModeF.at, backend.kbIcM]
    itrivial
  iapply HΦ
  icases Hr with (⟨%hx, -⟩ | ⟨%Herr, %bk, %γA, %cil, %d, %D, %i0, Hbk, %hpure, Hrows, Hnew, Hwb⟩)
  · ileft; ipureintro; exact hx
  iright
  isplitr
  · ipureintro; exact Herr
  iexists bk, γA, cil, d, D
  iframe Hbk Hwb
  isplitr
  · ipureintro; exact ⟨hpure.1, hpure.2.1⟩
  isplitl [Hrows]
  · iapply bootBackendRows_mono
    iframe Hrows
    simp only [storage.openOutM]
    iintro ⟨Hp, -⟩
    iexact Hp
  rw [bootBackendNew_M]
  iExactEq Hnew
  simp [BModeF.at, BMode.tagOf]

/-- **The leftover at the name is the plain constructor's file at the empty data** (`fileHoldsL`'s second arm). -/
theorem bootLeft.dbInitAt_fileHoldsL (p : GoString) :
    bootLeft.dbInitAt (GF := GF) p ⊢ backend.fileHoldsL p ∅ := by
  rcases hfs : backend.theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [bootLeft.dbInitAt, backend.onFs_none hfs]
    iintro H; iexfalso; iexact H
  · simp only [bootLeft.dbInitAt, backend.fileHoldsL, backend.onFs_some hfs]
    iintro ⟨%i, Hn, Ha⟩
    unfold backend.nameAtF backend.fileHoldsLF
    icases Hn with ⟨%R, %d, %b, %dq, %j, %qc, %h, %hp, #Hi, #Hs, Hpa, Hc, Hnm⟩
    iexists R, d, b, dq, j, qc, h
    iframe Hi Hs Hpa Hc Hnm
    isplitr
    · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.2⟩
    iright
    isplitr
    · ipureintro; rfl
    iexists i
    isplitr
    · ipureintro; exact hp.2.2.1
    rw [← bootLeft.dbInitArms_fileLeft]
    iexact Ha

/-- **`fileutil.Exist` of the backend path on the leftover**: `true` (`bootstrapBackend.existNamed.law` at the
whole claim, the file framed). -/
theorem bootLeft.dbInitAt_exist (hEx : bootstrapBackend.existNamed.law (GF := GF) (hG := hG)) (p : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ bootLeft.dbInitAt p }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #p))
    {{ (b : Bool), RET #b; bootLeft.dbInitAt p ∗ ⌜(b = false → (∅ : backend.Data) = ∅) ∧ (b = true → True)⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hfx⟩ HΦ
  rcases hfs : backend.theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [bootLeft.dbInitAt, backend.onFs_none hfs]
    iexfalso; iexact Hfx
  · have hsplit : bootLeft.dbInitAt (GF := GF) p ⊢ ∃ (i J : Fs.Ino), backend.onFs (backend.nameAtFQJ p 1 i J) ∗
        (backend.onFs (backend.nameAtFQJ p 1 i J) -∗ bootLeft.dbInitAt p) := by
      simp only [bootLeft.dbInitAt, backend.onFs_some hfs]
      iintro ⟨%i, Hn, Ha⟩
      have e : backend.nameAtF (GF := GF) p i = backend.nameAtFQ p 1 i := by
        unfold backend.nameAtF backend.nameAtFQ; rfl
      rw [e]
      icases (backend.nameAtFQ_J p 1 i).1 $$ Hn with ⟨%J, Hn⟩
      iexists i, J
      iframe Hn
      iintro Hn
      iexists i
      iframe Ha
      rw [e]
      iapply (backend.nameAtFQ_J p 1 i).2
      iexists J
      iexact Hn
    icases hsplit $$ Hfx with ⟨%i, %J, Hn, Hback⟩
    wp_apply (hEx p 1 i J) $$ [$Hpkg $Hn] as Hn
    iapply HΦ
    isplitl [Hn Hback]
    · iapply Hback $$ Hn
    ipureintro; exact ⟨fun _ => rfl, fun _ => trivial⟩

/-- **LAW proved (#85 item A4): `bootstrapBackend(cfg, false)` over an interrupted bbolt `init`'s leftover** at the
backend's path (see the file header). -/
theorem bootLeft.dbInit_law_holds (hB : bootstrapBackend.specFirstGen (GF := GF) (hG := hG))
    (hEx : bootstrapBackend.existNamed.law (GF := GF) (hG := hG)) :
    bootLeft.dbInit.law (GF := GF) (hG := hG) := by
  intro _ _ cfg N cl Lk Ir h1 h2 h3 h4
  exact bootLeft.backend_of_specL hB cfg N cl Lk Ir _ ∅ True h1 h2 h3 h4
    (bootLeft.dbInitAt_exist hEx _) (Or.inl rfl) (bootLeft.dbInitAt_fileHoldsL _)

end lemmas

end EtcdGrove
end Perennial
