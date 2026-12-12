/- Lean-first (no Rocq counterpart).

**C12: `bootstrappedWAL.catchUpWithBackend`** (I-CU, I-W, I-R, I-B; walcu, 2026-12-12; etcd fork `8b012706e4ed`,
`bootstrap.go:782-846`), over C12's handle laws (`CatchUpLaws`, `Ops.lean`), the backend's read law (`mrReadTx.law`,
named, D10) and the callees' specs.

SKELETON (does not land): `walCatchUpCUG.spec` is `walCatchUpCU.spec` (restartwalk `a2ab98b257`: srvRaftLogInv, G1,
G2 in the pre) with G3's pre fact (ledger `3e66f56af1`, deferred: D14 and kveq's DbCert merge) as one more
conjunct, the named premise.

Defs tier: every callee spec and law is a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.BootRestartWalk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixTie
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CatchUpReads
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.C12ReadTx
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.WalCatchUpRel
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadConsistentIndexRaftTerm
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetTerm
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetVote
public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__GetMetadataCC
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__GetIndex
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__GetTerm
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Bool
public import Spec.go_uber_org.zap.Logger__Info
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPairLog

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section c12
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **C12's spec with G3's named premise** (ledger `3e66f56af1`): `walCatchUpCU.spec` with
`⌜∀ n, r = some n → n ≤ (walLastRead w).commit⌝` in the pre. -/
abbrev walCatchUpCUG.spec (R : ImgR GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (BR : GName → GoInterface → backend.Data → IProp GF)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (MR : GName → GoInterface → backend.Data → IProp GF) (CU : Robust.WalAbs → w64 → Prop) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bw : Loc) (v : bootstrappedWAL) (γ : SrvRaft)
    (γw γd γf : GName) (w : Robust.WalAbs) (S : RaftState) (be : GoInterface) (D : backend.Data) (r : Option Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      bw ↦ v ∗ WOc γw v w S ∗ □ wal.crashImageR γ.cl S (walLastRead w) ∗
      □ walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) (walLastRead w) ∗
      □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ ⌜(walLastRead w).b ≤ uint.nat (metaIdx D)⌝ ∗ BR γd be D ∗ MR γd be D ∗ RestartTmp.dbCert γ r D ∗
      R.SD hG.goose_localGS γd γf (uint.nat (metaIdx D)) ∗
      ⌜∀ n, r = some n → n ≤ (walLastRead w).commit⌝ }}
    (App (App (Val (bw @!! go.GoType.PointerType bootstrappedWAL.ty @!! go!"catchUpWithBackend")) (Val #cfg))
      (Val #be))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ BR γd be D ∗
      ∃ (v' : bootstrappedWAL) (w' : Robust.WalAbs), bw ↦ v' ∗ WOc γw v' w' S ∗
        ⌜CU w' (metaIdx D) ∧ v'.lg' = v.lg' ∧ v'.haveWAL' = v.haveWAL'⌝ ∗
        (⌜w' = w⌝ ∨ ∃ σ0 σ' : StorContents, ⌜CR σ0 σ' w w'⌝ ∗ Robust.bootFixOf γ.cl S σ' ∗
          walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ0 ∗
          walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ') }}

/-- The last read of a made WAL is its history's last. -/
theorem walLastRead_made {md : Robust.WalMeta} {H : List StorContents} {m : Nat} {σ : StorContents}
    (h : H.getLast? = some σ) : walLastRead (.made md H m) = σ := by
  unfold walLastRead Robust.WalAbs.contents?
  show (H.getLast?).getD walFresh = σ
  rw [h]; rfl

/-- **The no-op arm's catch-up fact**: the last read's base at most `i` (G1) and its commit at least `i`. -/
theorem catchUpCommitGe_noop {w : Robust.WalAbs} {i : Nat} (hb : (walLastRead w).b ≤ i)
    (hc : i ≤ (walLastRead w).commit) : catchUpCommitGe w i := by
  intro md H m σ he hl
  subst he
  rw [walLastRead_made hl] at hb hc
  exact ⟨hb, hc⟩

/-- A hard state that may be `nil` is persistent (`hsRO`'s parts are). -/
private instance hsOpt_persistentC (p : Loc) (hs : HardStateM) : Persistent (hsOpt (GF := GF) p hs) := by
  unfold hsOpt hsRO; infer_instance

/-- `p.GetCommit()` of a hard state that may be `nil` (`hsOpt`): its commit. -/
private theorem getCommit_hsOptC (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetCommit")) (Val #()))
    {{ RET #hs.Commit'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGC.2 $$ Hpkg HΦ
  · iapply (hGC.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

/-- `p.GetTerm()` of a hard state that may be `nil` (`hsOpt`): its term. -/
private theorem getTerm_hsOptC (hGT : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetTerm")) (Val #()))
    {{ RET #hs.Term'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGT.2 $$ Hpkg HΦ
  · iapply (hGT.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

/-- `p.GetVote()` of a hard state that may be `nil` (`hsOpt`): its vote. -/
private theorem getVote_hsOptC (hGV : raftpb.HardState.GetVote.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetVote")) (Val #()))
    {{ RET #hs.Vote'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGV.2 $$ Hpkg HΦ
  · iapply (hGV.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

/-- The builtin `max` of two `uint64`s: the larger (`catchUpHS`'s term). -/
theorem wp_max_u64C (x y : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.max [go.uint64, go.uint64])) (Val #x)) (Val #y))
    {{ RET #(if uint.Z x ≤ uint.Z y then y else x); True }} := by
  wp_start
  wp_if_destruct
  · by_cases h : uint.Z x ≤ uint.Z y
    · simp only [h, ↓reduceIte]
      have : x = y := by word
      subst this; iapply HΦ; itrivial
    · simp only [h, ↓reduceIte]; iapply HΦ; itrivial
  · by_cases h : uint.Z x ≤ uint.Z y
    · simp only [h, ↓reduceIte]; iapply HΦ; itrivial
    · simp only [h, ↓reduceIte]
      have : x = y := by word
      subst this; iapply HΦ; itrivial

/-- **The consistent index read at a view pinned to `(a, b)`** (`readCIAU`): the index `a`, and the term `b` when
`a ≠ 0` (`0` otherwise). -/
theorem readCIAU_pinned (E : CoPset) (View Ψ : MetaCI → IProp GF) (a b : w64) :
    □ (|={⊤, E}=> ∃ m : MetaCI, View m ∗ ⌜m = (a, b)⌝ ∗ (View m ={E, ⊤}=∗ True)) ∗
      (Ψ (a, if a = W64 0 then W64 0 else b)) ⊢ readCIAU E View Ψ := by
  by_cases h0 : a = W64 0
  · simp only [h0, ↓reduceIte]
    iintro ⟨#Hv, HΨ⟩
    iunfold readCIAU
    iunfold readAU
    ihave Hv1 := Hv
    imod Hv1 with ⟨%m, Hvm, %hm, Hcl⟩
    imodintro
    iexists m
    iframe Hvm
    iintro Hvm
    imod Hcl $$ Hvm with -
    imodintro
    subst hm
    simp only [↓reduceIte]
    iexact HΨ
  · simp only [h0, ↓reduceIte]
    iintro ⟨#Hv, HΨ⟩
    iunfold readCIAU
    iunfold readAU
    ihave Hv1 := Hv
    imod Hv1 with ⟨%m, Hvm, %hm, Hcl⟩
    imodintro
    iexists m
    iframe Hvm
    iintro Hvm
    imod Hcl $$ Hvm with -
    imodintro
    subst hm
    simp only [h0, ↓reduceIte]
    ihave Hv2 := Hv
    imod Hv2 with ⟨%m', Hvm', %hm', Hcl'⟩
    imodintro
    iexists m'
    iframe Hvm'
    iintro Hvm'
    imod Hcl' $$ Hvm' with -
    imodintro
    subst hm'
    iexact HΨ

/-- No entry above the base of an empty log. -/
theorem plogTermAt_nil_above {b : entryID} {i : w64} (h : uint.Z b.index' < uint.Z i) :
    plogTermAt b [] i = none := by
  unfold plogTermAt
  rw [if_neg (by omega), if_neg (by omega)]
  simp

/-- `catchUpHS` when the term is raised. -/
theorem catchUpHS_raise {hs : HardStateM} {ci : Nat} {t rt : w64}
    (h : uint.Z hs.Term' < uint.Z (if uint.Z t ≤ uint.Z rt then rt else t)) :
    Robust.catchUpHS hs ci t rt = ⟨if uint.Z t ≤ uint.Z rt then rt else t, W64 0, W64 ci⟩ := by
  unfold Robust.catchUpHS; dsimp only; rw [if_pos h]

/-- `catchUpHS` when the term is kept. -/
theorem catchUpHS_keep {hs : HardStateM} {ci : Nat} {t rt : w64}
    (h : ¬ uint.Z hs.Term' < uint.Z (if uint.Z t ≤ uint.Z rt then rt else t)) :
    Robust.catchUpHS hs ci t rt = ⟨hs.Term', hs.Vote', W64 ci⟩ := by
  unfold Robust.catchUpHS; dsimp only; rw [if_neg h]

theorem walCatchUpCUG_holds (R : ImgR GF) (C : CatchUpWI GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (BR MR : GName → GoInterface → backend.Data → IProp GF)
    (hL : ∀ (cl : Cluster) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig), CatchUpLaws C WOc cl cfg)
    (hRT : Robust.mrReadTx.law BR MR)
    (hRCI : schema.ReadConsistentIndex.spec (GF := GF) (hG := hG))
    (hRCIRT : schema.ReadConsistentIndexRaftTerm.spec (GF := GF) (hG := hG))
    (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hGT : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (hGV : raftpb.HardState.GetVote.spec (GF := GF) (hG := hG))
    (hGM : raftpb.Snapshot.GetMetadata.specCC (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hEI : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (hET : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hBool : zap.Bool.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    walCatchUpCUG.spec R WOc BR catchUpRelR MR (fun w i => catchUpCommitGe w (uint.nat i)) := by
  intro cfg bw v γ γw γd γf w S be D r
  wp_start as ⟨#Hlg, Hbw, HWO, #Hci, #Hrok, #Hsrl, %hG1, HBR, HMR, #Hdb, HSD, %hG3⟩
  ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  wp_auto
  ihave ⟨HBR, %Hbi⟩ := hRT.1 γd be D $$ HBR
  obtain ⟨bi, rfl⟩ := Hbi
  dsimp only
  wp_apply (hRT.2 γd bi D) $$ [HBR HMR] as %rt ⟨HBR, HMR, %E, %View, %RT, %ViewR, #HmR, HRT, #Hv, #HvR⟩
  · iframe HBR HMR
  (try wp_auto)
  wp_apply_core (hRCI rt E View RT) $$ [HRT] [HΦ Hbw HWO HBR HMR HSD wal be cfg lg «$res0»]
  · iframe Hsch HRT
    iapply Robust.metaReadTx_of_R $$ HmR
  iapply readCIAU_pinned
  iframe Hv
  iintro HRT
  (try wp_auto)
  -- the record's rows at the last read
  ihave HWO := ((hL γ.cl cfg).split γw v w S).mp $$ HWO
  icases HWO with ⟨%σ, HWw, Hrows, %Hσ⟩
  iunfold walRecRowsC at Hrows
  icases Hrows with ⟨Hsnap, #Hhs, #Hents⟩
  ihave #Hci' := Hci
  iunfold wal.crashImageR at Hci'
  icases Hci' with ⟨%hCI, -, -⟩
  obtain ⟨hSH0, hRF0⟩ := hCI
  wp_apply (getCommit_hsOptC hGC v.st' σ.hs) $$ []
  · iexact Hhs
  (try wp_auto)
  by_cases hle : uint.Z (metaIdx D) ≤ uint.Z σ.hs.Commit'
  · -- the no-op arm (`bootstrap.go:785-787`)
    rw [decide_eq_true hle]
    (try wp_auto)
    ihave HWO : WOc γw v w S $$ [HWw Hsnap]
    · iapply ((hL γ.cl cfg).split γw v w S).mpr
      iexists σ
      iframe HWw
      iunfold walRecRowsC
      iframe Hsnap Hhs Hents
      ipureintro; exact Hσ
    have hcu : catchUpCommitGe w (uint.nat (metaIdx D)) := by
      apply catchUpCommitGe_noop hG1
      rw [← Hσ]; unfold StorContents.commit; word
    iapply HΦ
    iframe HBR
    isplitr
    · ipureintro; rfl
    iexists v, w
    iframe Hbw HWO
    isplitr
    · ipureintro; exact ⟨hcu, rfl, rfl⟩
    ileft; ipureintro; rfl
  rw [decide_eq_false hle]
  (try wp_auto)
  have hci0 : metaIdx D ≠ W64 0 := by intro h; rw [h] at hle; apply hle; word
  have hcl : σ.commit < uint.nat (metaIdx D) := by unfold StorContents.commit; word
  -- the image's facts at `ci`: a committed entry of a nonzero term, the raft-term key certified
  ihave #Hdb' := Hdb
  iunfold RestartTmp.dbCert at Hdb'
  icases Hdb' with ⟨#Himg, #Hconf, #Hrtk⟩
  ihave #Himg' := Himg
  iunfold srvImageOn at Himg'
  icases Himg' with ⟨-, Hpair⟩
  icases Hpair with (%H0 | #Hpair)
  · exfalso; exact hci0 H0
  ihave #HtP := srvRaftLogInv_termPos srvTermPos_of_cluster_holds ⟨γ, [], W64 0⟩ $$ Hsrl
  iunfold srvTermPos at HtP
  ispecialize HtP $$ %(metaIdx D) %(metaTermOf D) Hpair
  imod HtP with %HtNz
  iunfold RestartTmp.dsRt at Hrtk
  icases Hrtk with (%H1 | ⟨%rtt, %Hrtt, #HrtC⟩ | %H3)
  · exfalso; exact hci0 H1
  rotate_left
  · exfalso
    have := hG3 _ H3
    rw [← Hσ] at this
    omega
  obtain ⟨hrtt0, hrttK⟩ := Hrtt
  simp only [hci0, ↓reduceIte, decide_eq_false HtNz]
  (try wp_auto)
  -- the raft term saved with the index
  wp_apply (hRT.2 γd bi D) $$ [HBR HMR] as %rt2 ⟨HBR, HMR, %E2, %View2, %RT2, %ViewR2, #HmR2, HRT2, -, #HvR2⟩
  · iframe HBR HMR
  (try wp_auto)
  wp_apply_core (hRCIRT rt2 E2 View2 RT2 ViewR2) $$ [HRT2] [HΦ Hbw HWw Hsnap HBR HMR HSD «$res0» wal be cfg lg ci ciTerm]
  · iframe Hsch HRT2 HmR2
  iintro %x Hx HRT2
  ihave %Hx := HvR2 $$ Hx
  subst Hx
  rw [hrttK]
  simp only [raftTermRet]
  (try wp_auto)
  -- the record's snapshot index
  icases Hsnap with ⟨%co, Hsnap⟩
  wp_apply (hGM v.snapshot' (DFrac.own 1) _) $$ [Hsnap] as %pm ⟨Hm, Hmb⟩
  · iframe Hsnap
  wp_apply (hGI pm (DFrac.own 1) _) $$ [Hm] as Hm
  · iframe Hm
  ihave Hsnap := Hmb $$ Hm
  simp only [Option.map_some, Option.getD_some]
  rw [show (SnapMetaC.model { confState := co, index := some σ.base.index', term := some σ.base.term', uf := [] }).Index'
      = σ.base.index' from rfl]
  ihave %Hlen := entsPtsZ_len _ _ _ _ $$ Hents
  (try wp_auto)
  -- Go's `inLog`: the record's log holds `(ci, ciTerm)`
  have hRF : walReadFacts σ := by
    rw [Hσ]; exact hRF0
  have hbci : uint.Z σ.base.index' < uint.Z (metaIdx D) := by
    have := hRF.2.2.1; simp only [StorContents.b, StorContents.commit] at this hcl; word
  ihave Hents' := Hents
  iunfold entsPtsZ at Hents'
  icases Hents' with ⟨%ls, #Hs, #Hb⟩
  ihave %Hlsl := entsBigZ_length _ _ _ $$ Hb
  wp_join iprop(inLog_ptr ↦ decide (plogTermAt σ.base σ.ents (metaIdx D) = some (metaTermOf D)) ∗
      ci_ptr ↦ metaIdx D ∗ ciTerm_ptr ↦ metaTermOf D ∗ snapi_ptr ↦ σ.base.index' ∗ n_ptr ↦ v.ents'.len ∗
      wal_ptr ↦ bw ∗ bw ↦ v)
    with [inLog ci ciTerm snapi n wal Hbw] as ⟨inLog, ci, ciTerm, snapi, n, wal, Hbw⟩
  · -- a non-empty log
    rw [decide_eq_true hbci]
    (try wp_auto)
    have hn : 0 < σ.ents.length := by rw [Hlen.1]; word
    have Hbnd : 0 ≤ sint.Z (v.ents'.len - W64 1) ∧ sint.Z (v.ents'.len - W64 1) < sint.Z v.ents'.len := by
      constructor <;> word
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    have hkL : (sint.Z (v.ents'.len - W64 1)).toNat = σ.ents.length - 1 := by rw [Hlen.1]; word
    obtain ⟨eL, HeL⟩ : ∃ e, σ.ents[(sint.Z (v.ents'.len - W64 1)).toNat]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by rw [hkL]; omega)⟩
    have hLi : uint.nat eL.Index' = σ.b + σ.ents.length := by
      have := hRF.1 _ eL HeL; rw [hkL] at this; omega
    icases entsBigZ_lookup_RO _ ls σ.ents _ eL HeL $$ Hb with ⟨%lL, %HlL, #HlL⟩
    wp_apply wp_load_slice_index v.ents' (sint.Z (v.ents'.len - W64 1)) ls DFrac.discard lL Hbnd.1 $$ [Hs] as -
    · iframe Hs; ipureintro; exact HlL
    wp_apply hEI.1 lL DFrac.discard eL $$ [$HlL] as -
    (try wp_auto)
    by_cases hin : uint.Z (metaIdx D) ≤ uint.Z eL.Index'
    · rw [decide_eq_true hin]
      (try wp_auto)
      have Hbnd2 : 0 ≤ sint.Z (metaIdx D - σ.base.index' - W64 1) ∧
          sint.Z (metaIdx D - σ.base.index' - W64 1) < sint.Z v.ents'.len := by
        simp only [StorContents.b] at hLi; constructor <;> word
      simp only [Hbnd2, _root_.and_self, ↓reduceIte]
      have hk : (sint.Z (metaIdx D - σ.base.index' - W64 1)).toNat =
          (uint.Z (metaIdx D) - uint.Z σ.base.index' - 1).toNat := by
        simp only [StorContents.b] at hLi; word
      obtain ⟨e, He⟩ : ∃ e, σ.ents[(sint.Z (metaIdx D - σ.base.index' - W64 1)).toNat]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by rw [Hlen.1]; word)⟩
      icases entsBigZ_lookup_RO _ ls σ.ents _ e He $$ Hb with ⟨%l, %Hl, #Hl⟩
      wp_apply wp_load_slice_index v.ents' (sint.Z (metaIdx D - σ.base.index' - W64 1)) ls DFrac.discard l
        Hbnd2.1 $$ [Hs] as -
      · iframe Hs; ipureintro; exact Hl
      wp_apply hET.1 l DFrac.discard e $$ [$Hl] as -
      (try wp_auto)
      have hp : plogTermAt σ.base σ.ents (metaIdx D) = some e.Term' := by
        unfold plogTermAt
        rw [if_neg (by omega), if_neg (by omega), ← hk, He]; rfl
      rw [hp]
      have : decide (some e.Term' = some (metaTermOf D)) = decide (e.Term' = metaTermOf D) := by
        simp only [Option.some.injEq]
      rw [this]
      wp_join_done
    · rw [decide_eq_false hin]
      (try wp_auto)
      have hp : plogTermAt σ.base σ.ents (metaIdx D) = none := by
        unfold plogTermAt
        rw [if_neg (by omega), if_neg (by omega)]
        simp only [StorContents.b] at hLi
        rw [List.getElem?_eq_none (by word)]; rfl
      rw [hp]
      wp_join_done
  · -- an empty log: no entry at `ci`
    have hnil : σ.ents = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [Hlen.1]; word
    rw [hnil, plogTermAt_nil_above hbci]
    iframe
  -- the raised hard state `st`
  wp_apply (getTerm_hsOptC hGT v.st' σ.hs) $$ []
  · iexact Hhs
  wp_apply (getVote_hsOptC hGV v.st' σ.hs) $$ []
  · iexact Hhs
  (try wp_auto)
  wp_apply (wp_max_u64C (metaTermOf D) rtt)
  (try wp_auto)
  -- `st`'s fields, `catchUpHS`'s raised term and vote
  icases typedPointsto_split _ _ _ $$ «$r0» with Hst
  simp only [TypedPointsto.typedPointstoDef]
  icases Hst with ⟨Hsst, HsT, HsV, HsC, HsU, HsS, -⟩
  wp_apply (getTerm_hsOptC hGT v.st' σ.hs) $$ []
  · iexact Hhs
  (try wp_auto)
  wp_join iprop(∃ pt pv : Loc,
      «$r0_ptr».[raftpb.HardState, go!"Term"] ↦ pt ∗ pt ↦ (Robust.catchUpHS σ.hs (uint.nat (metaIdx D)) (metaTermOf D) rtt).Term' ∗
      «$r0_ptr».[raftpb.HardState, go!"Vote"] ↦ pv ∗ pv ↦ (Robust.catchUpHS σ.hs (uint.nat (metaIdx D)) (metaTermOf D) rtt).Vote')
    with [HsT HsV «$v0» «$v1» term st] as ⟨%pt, %pv, HsT, Hpt, HsV, Hpv⟩
  · rw [catchUpHS_raise Hif]
    (try wp_auto)
    simp only
    iexists _, _
    iframe HsT HsV
    iframe
  · rw [catchUpHS_keep Hif]
    simp only
    iexists _, _
    iframe HsT HsV
    iframe
  -- the log line
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply hU64 as %f1 -
  wp_apply hU64 as %f2 -
  wp_apply (getCommit_hsOptC hGC v.st' σ.hs) $$ []
  · iexact Hhs
  wp_apply hU64 as %f3 -
  wp_apply hU64 as %f4 -
  (try wp_auto)
  wp_apply hInt as %f5 -
  wp_apply hBool as %f6 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  (try wp_auto)
  wp_apply hInfo
  try (· iframe #)
  (try wp_auto)
  done

end c12

end Skel
end etcd_dist
end EtcdGrove
end Perennial
