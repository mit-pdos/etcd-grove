/- Lean-first (no Rocq counterpart).

**Pre-`SetRaftTerm` raft-term read observation for W68 (`bootMetaAtRT0`)** (I-B, I-CU, W68;
#92 7658817361, 7658845732, v6.1 Test #4).

Side defs module (touches NO existing spec, NO `Model2.okKey`, NO `InvServer.lean`, 0 TCB rows moved):
* Keeps `P.ok schema.metaName schema.raftTermKeyBytes = false` (`kbReal_ok_rt_false`), so
  `backend-il-s3`'s `hkSC` and `CindexBackend.lean:871`'s buffered term write inside the pre-commit
  hook remain 100% intact.
* Defines `isMetaBackendR` and `bootMetaAtRT0`, gating `metaReadTxR`'s raft-term read on
  `ciRaftTerm γ.ci (W64 0)` (which holds throughout `catchUpWithBackend`, strictly before
  `be.ci.SetRaftTerm(bwal.st.GetTerm())` at `bootstrap.go:724`): while `ciRaftTerm = 0`,
  `UnsafeSave` never invokes `UnsafeUpdateConsistentIndexRaftTerm`, so `ReadTx` reads the
  opened raft-term key `γ.ph.rk0 = metaRaftTermOf D`.
* Provides `metaValsR_frame`, `metaRangeSpecR_frame`, `metaReadTxR_frame`, `metaReadTxR_gate`,
  `isMetaBackendR_gate`, and `bootMetaAtRT0_gate` so `Robust.mrReadTx.law` uses `BR` directly as
  its lock token (`RT = BR`) and returns every borrowed resource (`metaSlot`, `rbOwnIn`,
  `rbClaimToks`, `applyThread`, `ciRaftTerm 0`) intact.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaView
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadR
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Framing an extra token `G` onto `metaValsR` (I-CU). -/
theorem metaValsR_frame (Tok G : IProp GF) (vs : GoSlice) (r : Option (w64 × w64)) :
    metaValsR (GF := GF) Tok vs r ⊢ metaValsR iprop(Tok ∗ G) vs r := by
  unfold metaValsR
  cases r with
  | none =>
    iintro (H | ⟨%s, #Hvs, #Hacc⟩)
    · ileft; iexact H
    · iright
      iexists s
      iframe Hvs
      iintro !> ⟨HT, HG⟩
      icases Hacc $$ HT with ⟨%dq, %bs, %hlen, Hs, Hback⟩
      iexists dq, bs
      isplitr; · ipureintro; exact hlen
      iframe Hs
      iintro Hs
      iframe HG
      iapply Hback $$ Hs
  | some p =>
    rcases p with ⟨i, t⟩
    iintro ⟨%s, #Hvs, #Hacc⟩
    iexists s
    iframe Hvs
    iintro !> ⟨HT, HG⟩
    icases Hacc $$ HT with ⟨%dq, Hs, Hback⟩
    iexists dq
    iframe Hs
    iintro Hs
    iframe HG
    iapply Hback $$ Hs

/-- Framing an extra token `G` onto `metaRangeSpecR` (I-CU). -/
theorem metaRangeSpecR_frame (r : GoInterfaceOk) (ViewR : Option (w64 × w64) → IProp GF)
    (Tok G : IProp GF) :
    metaRangeSpecR (GF := GF) r ViewR Tok ⊢ metaRangeSpecR r ViewR iprop(Tok ∗ G) := by
  iintro Hr
  iunfold metaRangeSpecR at Hr
  iunfold metaRangeSpecR
  iintro %b %key %Φ #HM #Hk ⟨HT, HG⟩ HΦ
  iapply Hr $$ %b %key %Φ HM Hk HT
  iintro %x %ks %vs Hx ⟨#Hv, HT⟩
  iapply HΦ $$ %x %ks %vs Hx
  isplitr [HT HG]
  · iapply metaValsR_frame $$ Hv
  · iframe HT HG

/-- Framing an arbitrary linear resource `F` onto `metaReadTxR`'s lock token `RT` (I-CU):
`RLock` takes `RT ∗ F`, keeps `F` beside the locked token `Tok`, and `RUnlock` returns `RT ∗ F` intact. -/
theorem metaReadTxR_frame (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF)
    (RT F : IProp GF) (ViewR : Option (w64 × w64) → IProp GF) :
    metaReadTxR (GF := GF) rt E View RT ViewR ⊢ metaReadTxR rt E View iprop(RT ∗ F) ViewR := by
  iintro #Htx
  iunfold metaReadTxR at Htx
  iunfold metaReadTxR
  iintro !> %Φ !> ⟨HRT, HF⟩ HΦ
  wp_apply Htx $$ [$HRT] as ⟨%Tok, HTok, #Hrd, #Hsv, #Hrt, #HRU⟩
  iapply HΦ
  iexists iprop(Tok ∗ F)
  isplitl [HTok HF]
  · iframe HTok HF
  isplitr
  · iunfold metaReader at Hrd
    icases Hrd with ⟨#Hi, #Ht⟩
    iunfold metaReader
    isplitr
    · iintro !>
      iunfold metaRangeSpec at Hi
      iunfold metaRangeSpec
      iintro %b %key %Ψ #HM #Hk ⟨HT, HF⟩ HAU
      iapply Hi $$ %b %key %Ψ HM Hk HT
      iapply readAU_wand $$ HAU
      iintro %m HΨ %ks %vs ⟨#Hv, HT⟩
      iapply HΨ $$ %ks %vs
      isplitr [HT HF]
      · iapply (metaValsA_mono _ _ vs m.1 (acc_gate Tok F)) $$ Hv
      · iframe HT HF
    · iintro !>
      iunfold metaRangeSpec at Ht
      iunfold metaRangeSpec
      iintro %b %key %Ψ #HM #Hk ⟨HT, HF⟩ HAU
      iapply Ht $$ %b %key %Ψ HM Hk HT
      iapply readAU_wand $$ HAU
      iintro %m HΨ %ks %vs ⟨#Hv, HT⟩
      iapply HΨ $$ %ks %vs
      isplitr [HT HF]
      · iapply (metaValsA_mono _ _ vs m.2 (acc_gate Tok F)) $$ Hv
      · iframe HT HF
  isplitr
  · iintro !>; iapply svRangeSpec_frame $$ Hsv
  isplitr
  · iintro !>; iapply metaRangeSpecR_frame $$ Hrt
  iintro !> %Φ' !> ⟨HTok, HF⟩ HΦ'
  wp_apply HRU $$ [$HTok] as HRT
  iapply HΦ'
  iframe HRT HF

/-- Equivalencing the lock token `RT` of `metaReadTxR` along a bi-implication (I-CU). -/
theorem metaReadTxR_equiv_RT (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF)
    (RT RT' : IProp GF) (ViewR : Option (w64 × w64) → IProp GF)
    (h1 : RT' ⊢ RT) (h2 : RT ⊢ RT') :
    metaReadTxR (GF := GF) rt E View RT ViewR ⊢ metaReadTxR rt E View RT' ViewR := by
  iintro #Htx
  iunfold metaReadTxR at Htx
  iunfold metaReadTxR
  iintro !> %Φ !> HRT' HΦ
  ihave HRT := h1 $$ HRT'
  wp_apply Htx $$ [$HRT] as ⟨%Tok, HTok, #Hrd, #Hsv, #Hrt, #HRU⟩
  iapply HΦ
  iexists Tok
  iframe HTok Hrd Hsv Hrt
  iintro !> %Φ' !> HTok HΦ'
  wp_apply HRU $$ [$HTok] as HRT
  iapply HΦ'
  iapply h2 $$ HRT

/-- `metaReadTxR` with the view-lending gate `G` in the reader's token (I-CU):
exact twin of `BootMetaView.metaReadTx_gate` preserving `metaRangeSpecR`. -/
theorem metaReadTxR_gate (rt : GoInterfaceOk) (E : CoPset) (V V' : MetaCI → IProp GF)
    (RT G : IProp GF) (ViewR : Option (w64 × w64) → IProp GF) :
    metaLend E V V' G ⊢ metaReadTxR rt E V' RT ViewR -∗
      metaReadTxR rt E V iprop(RT ∗ G) ViewR := by
  iintro #HL #Htx
  iunfold metaReadTxR at Htx
  iunfold metaReadTxR
  iintro !> %Φ !> ⟨HRT, HG⟩ HΦ
  wp_apply Htx $$ [$HRT] as ⟨%Tok, HTok, #Hrd, #Hsv, #Hrt, #HRU⟩
  iapply HΦ
  iexists iprop(Tok ∗ G)
  isplitl [HTok HG]
  · iframe HTok HG
  isplitr
  · iapply metaReader_gate $$ HL Hrd
  isplitr
  · iintro !>; iapply svRangeSpec_frame $$ Hsv
  isplitr
  · iintro !>; iapply metaRangeSpecR_frame $$ Hrt
  iintro !> %Φ' !> ⟨HTok, HG⟩ HΦ'
  wp_apply HRU $$ [$HTok] as HRT
  iapply HΦ'
  iframe HRT HG

/-- **`isMetaBackend` extended with `metaReadTxR`** (I-B, I-CU): `b.ReadTx()` returns a reader
satisfying `metaReadTxR rt E View RT ViewR` (and unlocked `metaReader`). -/
def isMetaBackendR (b : GoInterface) (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (ViewR : Option (w64 × w64) → IProp GF) : IProp GF :=
  iprop(∃ bi : GoInterfaceOk, ⌜b = GoInterface.ok bi⌝ ∗
    □ ({{ True }} (App (Val #(methods bi.ty go!"ReadTx" bi.v)) (Val #()))
       {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt);
          metaReadTxR rt E View RT ViewR ∗ metaReader rt E View (fun _ => iprop(True)) BL }}))

instance isMetaBackendR_persistent (b : GoInterface) (E : CoPset) (View : MetaCI → IProp GF)
    (RT BL : IProp GF) (ViewR : Option (w64 × w64) → IProp GF) :
    Persistent (isMetaBackendR b E View RT BL ViewR) := by
  unfold isMetaBackendR; infer_instance

/-- `isMetaBackendR` with the view-lending gate `G` in the tokens (I-B, I-CU). -/
theorem isMetaBackendR_gate (b : GoInterface) (E : CoPset) (V V' : MetaCI → IProp GF)
    (RT BL G : IProp GF) (ViewR : Option (w64 × w64) → IProp GF) :
    metaLend E V V' G ⊢ isMetaBackendR b E V' RT BL ViewR -∗
      isMetaBackendR b E V iprop(RT ∗ G) iprop(BL ∗ G) ViewR := by
  iintro #HL Hm
  iunfold isMetaBackendR at Hm
  icases Hm with ⟨%bi, %Hb, #HR⟩
  iunfold isMetaBackendR
  iexists bi
  isplitr; · ipureintro; exact Hb
  iintro !> %Φ !> - HΦ
  wp_apply HR as %rt ⟨#Htx, #Hrd⟩
  iapply HΦ
  isplitr
  · iapply metaReadTxR_gate $$ HL Htx
  · iapply metaReader_gate $$ HL Hrd

end defs

section rt0
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **Pre-`SetRaftTerm` boot-window meta reads of the backend `bl`** (I-B, I-CU, W68):
Persistent capability for reading `consistent_index`, `term` (at `bootView γ`), AND
`consistentIndexRaftTerm` (pinned to the opened value `γ.ph.rk0`) while `ciRaftTerm γ.ci (W64 0)`
is held in the reader lock token (`SetRaftTerm` has not yet run, so `UnsafeSave` never writes
`consistentIndexRaftTerm`). Keeps `Model2.okKey` untouched (`kbReal_ok_rt_false`), preserving
`backend-il-s3`'s `hkSC` invariant on buffered term writes. -/
def bootMetaAtRT0 (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b : GoInterface) : IProp GF :=
  iprop(⌜b = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗
    isMetaBackendR b (⊤ \ ↑applyN) (bootView γ)
      iprop(metaSlot γB P bl ∗ ciRaftTerm γ.ci (W64 0))
      iprop(token γ.pend ∗ metaSlot γB P bl)
      (fun x => iprop(⌜x = γ.ph.rk0⌝)))

instance bootMetaAtRT0_persistent (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams)
    (bl : Loc) (b : GoInterface) : Persistent (bootMetaAtRT0 (GF := GF) γ γB P bl b) := by
  unfold bootMetaAtRT0; infer_instance

/-- **Pre-`SetRaftTerm` boot-window meta reads gated at the pure view of `γ.m0`** (I-B, I-CU, W68):
combining `bootMetaAtRT0` with `consInv` and `applyThread γ s` (at a boot-window state `s`) yields
`isMetaBackendR` at `pureMeta γ.m0` and `ViewR x := ⌜x = γ.ph.rk0⌝`, with lock token
`(metaSlot γB P bl ∗ ciRaftTerm γ.ci (W64 0)) ∗ applyThread γ s` returned intact on `RUnlock`. -/
theorem bootMetaAtRT0_gate {Rw : TRow GF} (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams)
    (bl : Loc) (b : GoInterface) (s : ApplyState) (hs : bootWinSt γ s) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ bootMetaAtRT0 γ γB P bl b -∗
      isMetaBackendR b (⊤ \ ↑applyN) (pureMeta γ.m0)
        iprop(iprop(metaSlot γB P bl ∗ ciRaftTerm γ.ci (W64 0)) ∗ applyThread γ s)
        iprop(iprop(token γ.pend ∗ metaSlot γB P bl) ∗ applyThread γ s)
        (fun x => iprop(⌜x = γ.ph.rk0⌝)) := by
  iintro #Hinv Hm
  iunfold bootMetaAtRT0 at Hm
  icases Hm with ⟨-, #Hmb⟩
  ihave #HL := bootLend (Lk := Lk) γ s hs $$ Hinv
  iapply isMetaBackendR_gate $$ HL Hmb

/-- **v6.1 Test #4 compatibility (`hkSC` / `CindexBackend.lean:871`)**:
`Model2.okKey` does NOT classify `schema.raftTermKeyBytes` as an open-value key, so every real
backend instance `mvcc.KBReal.P d` satisfies `(KBReal.P d).ok meta raftTermKeyBytes = false` —
preserving `backend-il-s3`'s `hkSC` invariant for buffered pre-commit hook term writes
simultaneously with `bootMetaAtRT0`. -/
theorem kbReal_ok_rt_false (d : mvcc.KBReal) :
    (mvcc.KBReal.P d).ok go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes = false :=
  backend.BParams.ok_of_not_okKey (by decide)

end rt0

end EtcdGrove
end Perennial
