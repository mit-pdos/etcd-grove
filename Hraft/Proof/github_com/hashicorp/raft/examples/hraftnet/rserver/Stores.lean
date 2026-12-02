/-
(hraft_robust R6) **The restartable server's stores over raft's window families**: the disk's and the snapshot
store's contracts are fixed at their boot with the generation's families (`rgWl`, `rgWs`, `rgQc`, BootDefs.lean:
raft's once armed, or the bootstrap's lend); once raft is armed (`armedP`, persistent) the lend is impossible
(`bootLend` is `γb`'s `0`, `armedP` its `2`), so they are raft's own (`logWin`, `stWin`, `snapWin`) at any raft
context with the generation's `dur` (and the drawn protocol's `snapP`). Generic: each contract is invariant under a
persistent equivalence of its window family (`isLogStore_conv`, `isStableStore_conv`, `isSnapStore_conv`).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.BootDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.SnapsIface

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.service

section conv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : github_com.hashicorp.raft.Assumptions]

/-- **The log store contract is invariant under an equivalence of its window family.** -/
theorem isLogStore_conv (x : GoInterfaceOk) (own : LogAbs → IProp GF) (W W' : LogOp → IProp GF) :
    isLogStore x own W ∗ □ (∀ op, (W op -∗ W' op) ∗ (W' op -∗ W op)) ⊢ isLogStore x own W' := by
  iintro ⟨#H, #Hc⟩
  unfold isLogStore
  icases H with ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7⟩
  iframe H1 H2 H3 H7
  isplitr
  · imodintro
    iintro %sl %dq %ptrs %first %es %Φ %Hlen Hsl Hptrs HW HK
    icases Hc $$ %(LogOp.store first es) with ⟨Hto, Hfrom⟩
    iapply H4 $$ %sl %dq %ptrs %first %es %Φ %Hlen Hsl Hptrs [Hfrom HW] [HK]
    · iapply Hfrom $$ HW
    · iintro HW
      iapply HK
      iapply Hto $$ HW
  isplitr
  · imodintro
    iintro %p %first %e %Φ %Hf Hp HW HK
    icases Hc $$ %(LogOp.store first [e]) with ⟨Hto, Hfrom⟩
    iapply H5 $$ %p %first %e %Φ %Hf Hp [Hfrom HW] [HK]
    · iapply Hfrom $$ HW
    · iintro HW
      iapply HK
      iapply Hto $$ HW
  · imodintro
    iintro %main %mn %mx %Φ %Hmx HW HK
    icases Hc $$ %(LogOp.del main (uint.nat mn) (uint.nat mx)) with ⟨Hto, Hfrom⟩
    iapply H6 $$ %main %mn %mx %Φ %Hmx [Hfrom HW] [HK]
    · iapply Hfrom $$ HW
    · iintro HW
      iapply HK
      iapply Hto $$ HW

/-- **The stable store contract is invariant under an equivalence of its window family.** -/
theorem isStableStore_conv (x : GoInterfaceOk) (own : StableAbs → IProp GF) (W W' : StableOp → IProp GF) :
    isStableStore x own W ∗ □ (∀ op, (W op -∗ W' op) ∗ (W' op -∗ W op)) ⊢ isStableStore x own W' := by
  iintro ⟨#H, #Hc⟩
  unfold isStableStore
  icases H with ⟨#H1, #H2, #H3, #H4⟩
  iframe H1 H3
  isplitr
  · imodintro
    iintro %key %kb %v %Φ #Hk HW HK
    icases Hc $$ %(StableOp.setU kb v) with ⟨Hto, Hfrom⟩
    iapply H2 $$ %key %kb %v %Φ Hk [Hfrom HW] [HK]
    · iapply Hfrom $$ HW
    · iintro HW
      iapply HK
      iapply Hto $$ HW
  · imodintro
    iintro %key %vs %kb %vb %Φ #Hk #Hv HW HK
    icases Hc $$ %(StableOp.set kb vb) with ⟨Hto, Hfrom⟩
    iapply H4 $$ %key %vs %kb %vb %Φ Hk Hv [Hfrom HW] [HK]
    · iapply Hfrom $$ HW
    · iintro HW
      iapply HK
      iapply Hto $$ HW

/-- A sink's close obligation strengthened. -/
theorem isSink_conv (k : GoInterfaceOk) (id : GoString) (own : Option (List w8) → IProp GF)
    (Q Q' R : List w8 → IProp GF) :
    isSink k id own Q R ∗ □ (∀ bs, Q' bs -∗ Q bs) ⊢ isSink k id own Q' R := by
  iintro ⟨#H, #Hc⟩
  unfold isSink
  icases H with ⟨%Hty, #H1, #H2, #H3, #H4, #H5⟩
  iframe H1 H3 H4 H5
  isplitr
  · ipureintro; exact Hty
  imodintro
  iintro %bs %Φ Ho HQ HK
  iapply H2 $$ %bs %Φ Ho [HQ] HK
  iapply Hc $$ HQ

/-- **The snapshot store contract is invariant under an equivalence of its close obligation.** -/
theorem isSnapStore_conv (x : GoInterfaceOk) (own : SnapLatest → IProp GF) (eof : GoInterface)
    (Qc Qc' : SnapshotMeta → List w8 → IProp GF) :
    isSnapStore x own eof Qc ∗ □ (∀ m b, (Qc m b -∗ Qc' m b) ∗ (Qc' m b -∗ Qc m b)) ⊢
      isSnapStore x own eof Qc' := by
  iintro ⟨#H, #Hc⟩
  unfold isSnapStore
  icases H with ⟨#H1, #H2, #H3⟩
  iframe H2 H3
  imodintro
  iintro %ver %idx %term %cfgIdx %cfg %trans %Φ HK
  iapply H1 $$ %ver %idx %term %cfgIdx %cfg %trans %Φ
  isplit
  rotate_left
  · icases HK with ⟨-, HK⟩
    iexact HK
  icases HK with ⟨HK, -⟩
  iintro %k %id HF
  iapply HK $$ %k %id
  iintro %Qx %R HC
  imod HF $$ %Qx %R [HC] with ⟨%own', Hs, Ho⟩
  · iintro %bs %Hbs HQ HQx
    iapply HC $$ %bs %Hbs [HQ] HQx
    icases Hc $$ %(sinkMeta ver idx term cfgIdx cfg id bs) %bs with ⟨Hto, -⟩
    iapply Hto $$ HQ
  imodintro
  iexists own'
  iframe Ho
  iapply isSink_conv $$ [Hs]
  iframe Hs
  imodintro
  iintro %bs ⟨HQ, HQx⟩
  iframe HQx
  icases Hc $$ %(sinkMeta ver idx term cfgIdx cfg id bs) %bs with ⟨-, Hfrom⟩
  iapply Hfrom $$ HQ

end conv

section rg
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

instance armedP_persistent (rg : RG) : Persistent (armedP (GF := GF) rg) := by
  unfold armedP; infer_instance

/-- The bootstrap's lend is gone once raft is armed. -/
theorem bootLend_armedP (rg : RG) : bootLend (GF := GF) rg ∗ armedP rg ⊢ False := by
  iintro ⟨Hb, Ha⟩
  unfold bootLend armedP
  ihave %H := dghostVar_agree _ _ _ _ _ $$ Hb Ha
  exact absurd H (by decide)

/-- Raft's log window depends on its context only through `dur` and `fx`. -/
theorem logWin_dur (γ : GNames) (rc rc' : RCtx GF) (i : SID) (h : rc.dur = rc'.dur) (hfx : rc.fx = rc'.fx)
    (hhk : rc.hk = rc'.hk) (hpvd : rc.pvd = rc'.pvd) :
    logWin γ rc i = logWin γ rc' i := by
  cases rc; cases rc'; simp only at h hfx hhk hpvd; subst h hfx hhk hpvd; rfl

/-- Raft's stable window depends on its context only through `dur`. -/
theorem stWin_dur (γ : GNames) (rc rc' : RCtx GF) (i : SID) (h : rc.dur = rc'.dur) (hhk : rc.hk = rc'.hk)
    (hpvd : rc.pvd = rc'.pvd) :
    stWin γ rc i = stWin γ rc' i := by
  cases rc; cases rc'; simp only at h hhk hpvd; subst h hhk hpvd; rfl

/-- Raft's snapshot close obligation depends on its context only through `snapP` and `dur` (sw's `snapWin`). -/
theorem snapWin_snapP (γ : GNames) (rc rc' : RCtx GF) (i : SID) (h : rc.snapP = rc'.snapP)
    (h' : rc.dur = rc'.dur) : snapWin γ rc i = snapWin γ rc' i := by
  cases rc; cases rc'; simp only at h h'; subst h h'; rfl

/-- **The disk's log contract over raft's family**, once armed, at any raft context with the generation's `dur`
and the exact `FirstIndex` (`fx`). -/
theorem rg_isLogStore (K : HCluster GF) (j n : Nat) (rg : RG) (rc : RCtx GF) (hrc : rc.dur = rg.dn) (hfx : rc.fx = true)
    (hhk : rc.hk = RaftHooks.trivial) (hpvd : rc.pvd = false)
    (x : GoInterfaceOk) (own : LogAbs → IProp GF) :
    isLogStore x own (rgWl K j n rg) ∗ armedP rg ⊢ isLogStore x own (logWin (K.γs n) rc (sidJ j)) := by
  iintro ⟨#H, #Ha⟩
  iapply isLogStore_conv $$ [H]
  iframe H
  rw [logWin_dur (K.γs n) rc (rcW K n rg.dn) (sidJ j) hrc hfx hhk hpvd]
  iintro !> %op
  unfold rgWl
  isplitr
  · iintro (⟨-, HW⟩ | Hb)
    · iexact HW
    · iexfalso; iapply bootLend_armedP $$ [$Hb $Ha]
  · iintro HW; ileft; iframe HW; iexact Ha

/-- **The disk's stable contract over raft's family**, once armed. -/
theorem rg_isStableStore (K : HCluster GF) (j n : Nat) (rg : RG) (rc : RCtx GF) (hrc : rc.dur = rg.dn)
    (hhk : rc.hk = RaftHooks.trivial) (hpvd : rc.pvd = false) (x : GoInterfaceOk) (own : StableAbs → IProp GF) :
    isStableStore x own (rgWs K j n rg) ∗ armedP rg ⊢ isStableStore x own (stWin (K.γs n) rc (sidJ j)) := by
  iintro ⟨#H, #Ha⟩
  iapply isStableStore_conv $$ [H]
  iframe H
  rw [stWin_dur (K.γs n) rc (rcW K n rg.dn) (sidJ j) hrc hhk hpvd]
  iintro !> %op
  unfold rgWs
  isplitr
  · iintro (⟨-, HW⟩ | Hb)
    · iexact HW
    · iexfalso; iapply bootLend_armedP $$ [$Hb $Ha]
  · iintro HW; ileft; iframe HW; iexact Ha

/-- **The snapshot store's contract over raft's close obligation**, once armed. -/
theorem rg_isSnapStore (K : HCluster GF) (j n : Nat) (rg : RG) (rc : RCtx GF)
    (hrc : rc.snapP = snapP (K.γs n) (K.fcs n)) (hdur : rc.dur = rg.dn) (x : GoInterfaceOk)
    (own : SnapLatest → IProp GF) (eof : GoInterface) :
    isSnapStore x own eof (rgQc K j n rg) ∗ armedP rg ⊢
      isSnapStore x own eof (snapWin (K.γs n) rc (sidJ j)) := by
  iintro ⟨#H, #Ha⟩
  iapply isSnapStore_conv $$ [H]
  iframe H
  rw [snapWin_snapP (K.γs n) rc (rcW K n rg.dn) (sidJ j) hrc hdur]
  iintro !> %m %b
  unfold rgQc
  isplitr
  · iintro ⟨-, HW⟩; iexact HW
  · iintro HW; iframe HW; iexact Ha

/-- `rgQc` meets the snapshot store's `hQc` (from `snapWin_hQc`). -/
theorem rgQc_hQc (K : HCluster GF) (j n : Nat) (rg : RG) :
    ∀ m b, b.length < 2 ^ 63 → rgQc K j n rg m b ⊢
      (∃ svs : List github_com.hashicorp.raft.Server, m.Configuration'.Servers' ↦*□ svs) ∗ rgQc K j n rg m b := by
  intro m b hb
  unfold rgQc
  iintro ⟨#Ha, HW⟩
  ihave ⟨Hs, HW⟩ := snapWin_hQc _ _ _ m b hb $$ HW
  iframe Hs HW
  iexact Ha

end rg

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
