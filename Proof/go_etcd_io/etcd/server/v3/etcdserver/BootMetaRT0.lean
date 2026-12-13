/- Lean-first (no Rocq counterpart).

**Pre-`SetRaftTerm` raft-term read observation for W68 (`bootMetaAtRT0`)** (I-B, I-CU, W68;
#92 7658817361, 7658845732, v6.1 Test #4).

Side defs module (keeps `P.ok schema.metaName schema.raftTermKeyBytes = false`, `kbReal_ok_rt_false`, so
`backend-il-s3`'s `hkSC` and `CindexBackend.lean`'s buffered term write inside the pre-commit hook stay intact):
* `metaValsR_frame`, `metaRangeSpecR_frame`, `metaReadTxR_frame`, `metaReadTxR_gate`, `isMetaBackendR`(`_gate`):
  framing and gating of the raft-term read.
* (W68 lead 3, ledger 2026-12-13, codex-1 #92 7681022792) `bootMetaAtRT0`, narrowed to the RT0 observation: locked
  reads only (`isMetaBackendRL`), at every boot-window state, the apply thread's half in the reader's token once;
  `bootstrapBackend.metaRT0.law`, its producer at the open (proved in `MetaRT0Law.lean`); `rt_cur`, the raft-term
  key's currency from the protocol's `hkcP` row and the CI's pending history cell (`ciRaftTerm γ.ci 0`).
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

/-- (I-B, I-CU; W68 lead 3, ledger 2026-12-13) **`isMetaBackendR`'s locked reads only**: `b.ReadTx()` returns a
reader satisfying `metaReadTxR rt E View RT ViewR` (no unlocked reader: the RT0 observation reads under `RLock`). -/
def isMetaBackendRL (b : GoInterface) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF)
    (ViewR : Option (w64 × w64) → IProp GF) : IProp GF :=
  iprop(∃ bi : GoInterfaceOk, ⌜b = GoInterface.ok bi⌝ ∗
    □ ({{ True }} (App (Val #(methods bi.ty go!"ReadTx" bi.v)) (Val #()))
       {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt); metaReadTxR rt E View RT ViewR }}))

instance isMetaBackendRL_persistent (b : GoInterface) (E : CoPset) (View : MetaCI → IProp GF)
    (RT : IProp GF) (ViewR : Option (w64 × w64) → IProp GF) :
    Persistent (isMetaBackendRL b E View RT ViewR) := by
  unfold isMetaBackendRL; infer_instance

/-- **Pre-`SetRaftTerm` boot-window reads of the backend `bl`, the RT0 observation** (I-B, I-CU, W68; narrowed by
W68 lead 3, ledger 2026-12-13, codex-1 #92 7681022792): at every boot-window state `s`, `ReadTx()`'s locked reads,
for the reader's slot with `ciRaftTerm γ.ci 0` and the apply thread's half `applyThread γ s` (one combined read:
the boot view's loan and the raft-term read's currency, given back by `RUnlock`), return the pure view of `γ.m0`
for `consistent_index`/`term` and the opened raft-term key `γ.ph.rk0` for `consistentIndexRaftTerm`: while
`ciRaftTerm = 0` the CI's history cell is pending, so the committed keys' row (`hkcP`'s `hkcRt`) pins the key.
Produced by `bootstrapBackend.metaRT0.law` at the open. -/
def bootMetaAtRT0 (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b : GoInterface) : IProp GF :=
  iprop(⌜b = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗
    □ ∀ s : ApplyState, ⌜bootWinSt γ s⌝ -∗
      isMetaBackendRL (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl) (⊤ \ ↑applyN) (pureMeta γ.m0)
        iprop(iprop(metaSlot γB P bl ∗ ciRaftTerm γ.ci (W64 0)) ∗ applyThread γ s)
        (fun x => iprop(⌜x = γ.ph.rk0⌝)))

instance bootMetaAtRT0_persistent (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams)
    (bl : Loc) (b : GoInterface) : Persistent (bootMetaAtRT0 (GF := GF) γ γB P bl b) := by
  unfold bootMetaAtRT0; infer_instance

/-- `bootMetaAtRT0` at any interface value equal to the backend's. -/
theorem bootMetaAtRT0_be (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b b' : GoInterface) :
    bootMetaAtRT0 (GF := GF) γ γB P bl b ⊢ ⌜b' = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ -∗ bootMetaAtRT0 γ γB P bl b' := by
  iintro #H %Hb
  iunfold bootMetaAtRT0 at H
  icases H with ⟨%Hb0, #H⟩
  subst Hb0 Hb
  iunfold bootMetaAtRT0
  isplitr
  · ipureintro; rfl
  iexact H

/-- (I-B, I-CU; W68 lead 3, ledger 2026-12-13, codex-1 #92 7681022792 §3) **The RT0 observation at the open**: at
names `γA` whose protocol invariant is allocated, every backend opened at the names' physical names (its committed
hook keys' name the backend's, their history cell the protocol's consistent index's: `rfl` at every open) gives
`bootMetaAtRT0`.
The sibling of `bootstrapBackend.metaSnap.law`, proved from the real backend's specs (`bootstrapBackend.metaRT0_real`,
`MetaRT0Law.lean`), with `isBackend` in hand at the open (`bootstrapBackend`'s restart arm, which carries the result
in `bootBackendRowsRX`'s `#HbootRT0`). At every batch-lock resource `Pk` and row `Pr`: the reads never use them. -/
abbrev bootstrapBackend.metaRT0.law : Prop :=
  ∀ (γA : ApplyNames) (Rw : TRow GF) (Lk : TLink GF),
    inv applyN (consInv (GF := GF) γA Rw Lk) ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    □ (∀ (γB : backend.BNames) (P : backend.BParams),
        ⌜ciKeys P ∧ γA.ph.hkc = γB.hkc ∧ γA.ph.rs = γA.ci.rs⌝ -∗
        ∀ (W Pk : IProp GF) (b : Loc) (Pr : GMap GoString backend.BktData → IProp GF),
          backend.isBackend γB P W Pk b Pr -∗
          bootMetaAtRT0 γA γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b))

/-- (I-CU; W68 lead 3) **The current backend's committed raft-term key, while the raft term is 0**: the holder of
the apply thread's half (the names `γ.ph` current) and of `ciRaftTerm γ.ci 0` (the CI's history cell pending), with
a resource `R` that agrees with the backend's half of its committed hook keys at `hkData P D` (a held read
transaction's, `rtHeld_hkc`), learns that their raft-term key is the opened one: the protocol's half `hkcP` carries
the row `hkcRt`, whose shot disjunct the pending cell refutes. -/
theorem rt_cur {Rw : TRow GF} (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data)
    (s : ApplyState) (hhkc : γ.ph.hkc = γB.hkc) (hrs : γ.ph.rs = γ.ci.rs) (R : IProp GF)
    (hR : ∀ d, R ∗ backend.hkcOwn γB d ⊢ R ∗ backend.hkcOwn γB d ∗ ⌜d = backend.hkData P D⌝)
    (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γ Rw Lk) ⊢ applyThread γ s -∗ ciRaftTerm γ.ci (W64 0) -∗ R ={⊤}=∗
      applyThread γ s ∗ ciRaftTerm γ.ci (W64 0) ∗ R ∗ ⌜hkRk (backend.hkData P D) = γ.ph.rk0⌝ := by
  iintro #Hinv Hst Hrt HR
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := Lk) γ $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt, Hhc, %Hwm⟩
  iunfold hkcP at Hhc
  icases Hhc with ⟨%d, Hd, %Hok, #Hrr⟩
  ihave Hd : backend.hkcOwn γB d $$ [Hd]
  · iunfold backend.hkcOwn; rw [← hhkc]; iexact Hd
  icases (hR d) $$ [$HR $Hd] with ⟨HR, Hd, %Heq⟩
  iunfold ciRaftTerm at Hrt
  icases Hrt with ⟨Hrt, Hra⟩
  iunfold rsA at Hra
  icases Hra with (⟨-, Hp⟩ | ⟨%Hne, -⟩)
  rotate_left
  · exact absurd rfl Hne
  ihave Hp : rsPend (GF := GF) γ.ph.rs $$ [Hp]
  · rw [hrs]; iexact Hp
  icases hkcRt_pend γ.ph d $$ [$Hp $Hrr] with ⟨Hp, %Hrk⟩
  imod Hclose $$ [Hci Hr HL Hk Hs Hm Hw Hrel Hfzt Hd] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s0 s0 mi w (Int.le_refl _) s0.eff s0.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    iframe Hk Hs Hm Hw Hrel Hfzt
    isplitr; · ipureintro; exact Hmk
    isplitr; · ipureintro; exact Hk0
    isplitr; · ipureintro; exact Hw0
    isplitl [Hd]
    · iunfold hkcP
      iexists d
      iunfold backend.hkcOwn at Hd
      rw [hhkc]
      iframe Hd Hrr
      ipureintro; exact Hok
    ipureintro; exact Hwm
  imodintro
  iunfold applyThread
  iframe Hst Hcu HR
  isplitl [Hrt Hp]
  · iunfold ciRaftTerm
    iframe Hrt
    iunfold rsA
    ileft
    rw [← hrs]
    iframe Hp
    ipureintro; rfl
  ipureintro
  rw [← Heq]; exact Hrk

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
