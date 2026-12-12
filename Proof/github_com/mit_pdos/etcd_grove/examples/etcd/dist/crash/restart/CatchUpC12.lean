/- Lean-first (no Rocq counterpart).

**C12: `bootstrappedWAL.catchUpWithBackend`** (I-CU, I-W, I-R, I-B; walcu, 2026-12-12; etcd fork `8b012706e4ed`,
`bootstrap.go:782-846`), over C12's handle laws (`CatchUpLaws`, `Ops.lean`), the backend's read law (`mrReadTx.law`,
named, D10) and the callees' specs.

SKELETON (does not land): `walCatchUpCUG.spec` is `walCatchUpCU.spec` (restartwalk `a2ab98b257`: srvRaftLogInv, G1,
G2 in the pre) with G3's pre fact (ledger `3e66f56af1`, deferred: D14 and kveq's DbCert merge) as one more
conjunct, the named premise, and arm B's `hBootLenB` (the backend's index past the boot batch when it is ahead of
the WAL; `confRowW`'s boot-prefix arm otherwise), a second named pre conjunct.

Defs tier: every callee spec and law is a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.BootRestartWalk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixTie
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CatchUpReads
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.C12ReadTx
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.WalCatchUpRel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CatchUpSnap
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
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotOwn
public import Proof.go_etcd_io.raft.v3.PbCsOwn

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
      bw ↦ v ∗ WOc γw v w S ∗
      (∃ id cid : w64, v.meta' ↦□ snapshotMetadata.mk id cid) ∗ □ wal.crashImageR γ.cl S (walLastRead w) ∗
      □ walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) (walLastRead w) ∗
      □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ ⌜(walLastRead w).b ≤ uint.nat (metaIdx D)⌝ ∗ BR γd be D ∗ MR γd be D ∗ RestartTmp.dbCert γ r D ∗
      □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx D)) ∗ ⌜cfg.UnsafeNoFsync' = false⌝ ∗
      ⌜∀ n, r = some n → n ≤ (walLastRead w).commit⌝ ∗
      ⌜(walLastRead w).commit < uint.nat (metaIdx D) → γ.cl.bootLen ≤ uint.nat (metaIdx D)⌝ }}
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

/-- An entry at `i` above the base: `i` is within the log. -/
theorem plogTermAt_some_le {b : entryID} {es : List EntryM} {i t : w64} (hb : uint.Z b.index' < uint.Z i)
    (h : plogTermAt b es i = some t) : uint.nat i ≤ uint.nat b.index' + es.length := by
  unfold plogTermAt at h
  rw [if_neg (by omega), if_neg (by omega)] at h
  have hl : (uint.Z i - uint.Z b.index' - 1).toNat < es.length := by
    apply Classical.byContradiction; intro hc
    rw [List.getElem?_eq_none (by omega)] at h
    simp at h
  word

/-- **The raised hard state's literal freezes** (`bootstrap.go:803`): `&raftpb.HardState{Term, Vote, Commit}` with
its three fields set, not empty, is a frozen hard state at its canonical content (`walHsIn`, `Save`'s argument). -/
theorem hsLit_walHsIn (l pt pv pc : Loc) (h : HardStateM) (c : w64) (hc : h.Commit' = c)
    (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32) (E : CoPset)
    (hne : ¬ hsEmptyP h) (hn : l ≠ null) :
    (l.[raftpb.HardState, go!"Term"] ↦ pt ∗ pt ↦ h.Term' ∗ l.[raftpb.HardState, go!"Vote"] ↦ pv ∗ pv ↦ h.Vote' ∗
      l.[raftpb.HardState, go!"Commit"] ↦ pc ∗ pc ↦ c ∗ l.[raftpb.HardState, go!"state"] ↦ st ∗
      l.[raftpb.HardState, go!"sizeCache"] ↦ sc ∗ l.[raftpb.HardState, go!"unknownFields"] ↦ slice.nil :
      IProp GF) ⊢ |={E}=> walHsIn l h := by
  subst hc
  iintro ⟨HT, Ht, HV, Hv, HC, Hc, Hst, Hsc, Hus⟩
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HT with #HT
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HV with #HV
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HC with #HC
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ht with #Ht
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hv with #Hv
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hc with #Hc
  imod (pbMsg_alloc raftpb.HardState l st sc slice.nil [] E
      (by rw [show PbGoType.goTy raftpb.HardState = raftpb.HardState.ty from rfl, pbSchemaOf_hardState]
          exact ufWire_nil _)) $$ [Hst Hsc Hus Hnil] with #Hpb
  · iframe
  imodintro
  have hcan : walHsCanon h = ⟨some h.Term', some h.Vote', some h.Commit', []⟩ := by
    unfold walHsCanon; rw [if_neg hne]
  iunfold walHsIn
  iright
  iexists walHsCanon h
  isplitr
  · rw [hcan]
    unfold hsRoC hsCells
    iframe Hpb
    iexists pt, pv, pc
    unfold optCell
    iframe HT Ht HV Hv HC Hc
    ipureintro; exact hn
  · ipureintro; exact ⟨walHsCanon_model h, Or.inr rfl⟩

/-- A frozen hard state is what the getters read (copy of `bootstrapWALFromSnapshot.lean`'s private lemma). -/
theorem walHsIn_hsOptC (p : Loc) (h : HardStateM) : walHsIn (GF := GF) p h ⊢ hsOpt p h := by
  unfold walHsIn hsOpt hsRO hsRoC hsCells
  iintro (%H | ⟨%c, ⟨⟨%pt, %pv, %pc, %Hnn, #HT, #cT, #HV, #cV, #HC, #cC⟩, #Hpb⟩, %Hm⟩)
  · ileft; ipureintro; exact H
  · iright
    obtain ⟨hm, -⟩ := Hm
    subst hm
    ihave #cT' := optCell_cellRO pt c.term $$ cT
    ihave #cV' := optCell_cellRO pv c.vote $$ cV
    ihave #cC' := optCell_cellRO pc c.commit $$ cC
    iexists pt, pv, pc, c.uf
    simp only [WalHsC.model]
    rw [show (W64 0) = zero_val w64 from rfl]
    iframe HT cT' HV cV' HC cC' Hpb
    ipureintro; exact Hnn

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

/-- A pure consequence of a resource, the resource kept. -/
theorem sep_keep_pure {P : IProp GF} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ P ∗ ⌜φ⌝ := by
  iintro HP
  ihave H : iprop(P ∧ ⌜φ⌝) $$ [HP]
  · isplit
    · iexact HP
    · iapply h; iexact HP
  icases H with ⟨HP, %hφ⟩
  iframe HP; ipureintro; exact hφ

/-- **An owned `walpb.Snapshot` at `sp` of metadata `md`, its `ConfState` field at `pc`** (I-W: the catch-up's
snapshot argument, owned by the calling thread, its conf state `csOwnP pc` included; route O with the pointer pinned,
ledger `76f746ec006` and `d04457605bc` (G8)). Written field for field as pinsnap's `snapOwnPin sp c sc csc pc`
(pbfrac-2, `/shared/tmp/zeldovich-proving-3/pinsnap/spec-text.md`): once that lands this is
`∃ c, snapOwnAnyAt pc sp c ∗ ⌜…⌝`, and the realization of `cuSnapOwnG8` is `SaveSnapshot.specOwnedAt` at `pc`
(`walSnapOwnAtP Mr pc`, adding `snapEnc c = Mr.encSnap md al` as `walSnapIn` does). To move to `Ops.lean` with the
`cu.snap.law` swap. -/
def walSnapOwnInP (sp pc : Loc) (md : SnapshotMetadataM) : IProp GF :=
  iprop(∃ (c : WalEnc.WalSnapC) (sc csc : w32)
      (st : google_golang_org.protobuf.internal.impl.MessageState) (pi pt : Loc) (us : GoSlice),
    ⌜sp ≠ null⌝ ∗
    sp.[go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot, go!"state"] ↦ st ∗
    sp.[go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot, go!"Index"] ↦ pi ∗ recCell pi c.index ∗
    sp.[go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot, go!"Term"] ↦ pt ∗ recCell pt c.term ∗
    sp.[go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot, go!"ConfState"] ↦ pc ∗
      walCsOwnOpt pc c.confState csc ∗
    sp.[go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot, go!"unknownFields"] ↦ us ∗ us ↦* c.uf ∗
    sp.[go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot, go!"sizeCache"] ↦ sc ∗
    ⌜ufWire WalEnc.walSnapSchema c.uf⌝ ∗
    ⌜c.model = md ∧ c.index = some md.Index' ∧ c.term = some md.Term' ∧ c.confState.isSome⌝)

/-- The conf state `buildConfStateFromV3store` returns (`bcsBuild.law`: only `Voters`, `Learners` set) as the WAL's
content: `AutoLeave` nil, no other list, no unknown fields. -/
def bcsWalCs (c : ConfStateM) : WalEnc.WalCsC := ⟨c.Voters', c.Learners', [], [], none, []⟩

open Iris.ProofMode in
/-- **Arm B's snapshot literal, owned** (`bootstrap.go:826`, `&walpb.Snapshot{Index: new(ci), Term: new(ciTerm),
ConfState: &cs}`): the literal at `sp`, its two fresh cells, `&cs` holding `buildConfStateFromV3store`'s value with its
two lists, make the owned snapshot of metadata `(c, i, t)` at the conf state pointer `pc` (`walSnapOwnInP`). -/
theorem walSnapLit_ownInP (sp pi pt pc : Loc) (i t : w64) (cs : raftpb.ConfState) (c : ConfStateM)
    (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32) (E : CoPset)
    (hcs : cs = { (zero_val raftpb.ConfState) with Voters' := cs.Voters', Learners' := cs.Learners' })
    (hc : c.VotersOutgoing' = [] ∧ c.LearnersNext' = [] ∧ c.AutoLeave' = false) :
    (sp ↦ (go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.mk st pi pt pc slice.nil sc) ∗
      pi ↦ i ∗ pt ↦ t ∗ pc ↦ cs ∗ cs.Voters' ↦* c.Voters' ∗ cs.Learners' ↦* c.Learners' : IProp GF) ⊢
      |={E}=> walSnapOwnInP sp pc ⟨c, i, t⟩ := by
  iintro ⟨Hsp, Hpi, Hpt, Hpc, Hv, Hl⟩
  ihave %Hn := typedPointsto_not_null _ _ _ $$ Hsp
  iStructNamed Hsp
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hpi with #Hpi
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hpt with #Hpt
  have hvo : cs.VotersOutgoing' = slice.nil := by rw [hcs]; rfl
  have hln : cs.LearnersNext' = slice.nil := by rw [hcs]; rfl
  have hal : cs.AutoLeave' = null := by rw [hcs]; rfl
  have huf : cs.unknownFields' = slice.nil := by rw [hcs]; rfl
  ihave Hcs : csOwnP pc (bcsWalCs c).toCSC cs.sizeCache' $$ [Hpc Hv Hl]
  · iapply csOwnP_of_struct pc cs (bcsWalCs c).toCSC
    simp only [bcsWalCs, WalEnc.WalCsC.toCSC]
    iframe Hpc Hv Hl
    rw [hvo, hln, hal, huf]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSlice_nil
    isplitr
    · unfold optCell; ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    · ipureintro; exact ufWire_nil _
  ihave Hus : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imodintro
  unfold walSnapOwnInP
  iexists (⟨some i, some t, some (bcsWalCs c), []⟩ : WalEnc.WalSnapC), sc, cs.sizeCache', st, pi, pt, slice.nil
  iframe
  unfold recCell walCsOwnOpt
  iframe Hpi Hpt Hcs
  isplitr
  · ipureintro; exact Hn
  isplitr
  · ipureintro; exact ufWire_nil _
  ipureintro
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨?_, rfl, rfl, rfl⟩
  cases c
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- (G6 route O + G8, NAMED, not landed: ledger `76f746ec006`, `d04457605bc`; walcu swaps `cu.snap.law` for it in
`Ops.lean`; its realizer obligation is pbfrac-2's pinned owned `SaveSnapshot`) **Arm B's `SaveSnapshot` on an owned
snapshot, given back at the same conf state pointer** (I-W, I-CU; `bootstrap.go:826`). -/
abbrev cuSnapOwnG8 (C : CatchUpWI GF) : Prop :=
  ∀ (γw : GName) (wl : Loc) (w : Robust.WalAbs) (S : RaftState) (σ : StorContents) (sp pc : Loc)
    (md : SnapshotMetadataM),
  σ.commit < uint.nat md.Index' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ C.WOw γw wl w S σ ∗
      walSnapOwnInP sp pc md }}
    (App (Val (wl @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"SaveSnapshot"))
      (Val #sp))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ walSnapOwnInP sp pc md ∗
      ∃ w' : Robust.WalAbs, C.WOs γw wl w' S σ md ∗
        ⌜∀ md' H m, w = .made md' H m → w' = .made md' (H ++ [σ]) (H ++ [σ]).length⌝ }}

theorem walCatchUpCUG_holds (R : ImgR GF) (C : CatchUpWI GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (BR MR : GName → GoInterface → backend.Data → IProp GF)
    (hL : ∀ (cl : Cluster) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig), CatchUpLaws C WOc cl cfg)
    (hRT : Robust.mrReadTx.law BR MR) (hBC : Robust.bcsBuild.law BR) (hSnapO : cuSnapOwnG8 C)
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
  wp_start as ⟨#Hlg, Hbw, HWO, ⟨%mid, %mcid, #Hmeta⟩, #Hci, #Hrok, #Hsrl, %hG1, HBR, HMR, #Hdb, #HSD, %hns, %hG3, %hBootLenB⟩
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
  wp_apply_core (hRCI rt E View RT) $$ [HRT] [HΦ Hbw HWO HBR HMR wal be cfg lg «$res0»]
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
  wp_apply_core (hRCIRT rt2 E2 View2 RT2 ViewR2) $$ [HRT2] [HΦ Hbw HWw Hsnap HBR HMR «$res0» wal be cfg lg ci ciTerm]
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
  icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨«$r0», %Hr0nn⟩
  icases typedPointsto_split _ _ _ $$ «$r0» with Hst
  simp only [TypedPointsto.typedPointstoDef]
  icases Hst with ⟨Hsst, HsT, HsV, HsC, HsU, HsS, -⟩
  wp_apply (getTerm_hsOptC hGT v.st' σ.hs) $$ []
  · iexact Hhs
  (try wp_auto)
  wp_join iprop(∃ pt pv : Loc,
      «$r0_ptr».[raftpb.HardState, go!"Term"] ↦ pt ∗ pt ↦ (Robust.catchUpHS σ.hs (uint.nat (metaIdx D)) (metaTermOf D) rtt).Term' ∗
      «$r0_ptr».[raftpb.HardState, go!"Vote"] ↦ pv ∗ pv ↦ (Robust.catchUpHS σ.hs (uint.nat (metaIdx D)) (metaTermOf D) rtt).Vote' ∗
      st_ptr ↦ «$r0_ptr»)
    with [HsT HsV «$v0» «$v1» term st] as ⟨%pt, %pv, HsT, Hpt, HsV, Hpv, st⟩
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
  -- the raised hard state, frozen: `Save`'s argument
  have hW : (W64 (uint.nat (metaIdx D) : Int)) = metaIdx D := by word
  have hstC : (Robust.catchUpHS σ.hs (uint.nat (metaIdx D)) (metaTermOf D) rtt).Commit' = metaIdx D := by
    rw [Robust.catchUpHS_commit, hW]
  have hstNe : ¬ hsEmptyP (Robust.catchUpHS σ.hs (uint.nat (metaIdx D)) (metaTermOf D) rtt) := by
    intro he; exact hci0 (hstC ▸ he.2.2)
  imod (hsLit_walHsIn «$r0_ptr» pt pv «$v2_ptr» _ (metaIdx D) hstC _ _ ⊤ hstNe Hr0nn)
    $$ [HsT Hpt HsV Hpv HsC «$v2» Hsst HsS HsU] with #Hwin
  · iframe
  by_cases hin : plogTermAt σ.base σ.ents (metaIdx D) = some (metaTermOf D)
  rotate_left
  · -- arm B (`bootstrap.go:825-840`)
    rw [decide_eq_false hin]
    (try wp_auto)
    ihave %Hlgnn := zapLoggerOk_ne_null cfg.Logger' $$ Hlg
    wp_apply (hBC γd bi D cfg.Logger') $$ [HBR] as %cs ⟨HBR, %c, %Hc, Hvs, Hls⟩
    · iframe HBR
      ipureintro; exact Hlgnn
    (try wp_auto)
    -- the snapshot `(ci, ciTerm)` at the backend's conf state `c`: valid (`catchUp_snapValid`), so the read at it is
    -- tied by the boot law (`bootFixOf_armB`, raft's commit below `ci` by `cu.raftView` (a))
    icases sep_keep_pure ((hL γ.cl cfg).made γw v.w' w S σ) $$ HWw with ⟨HWw, %hwm⟩
    obtain ⟨md0, H, m, hwm⟩ := hwm
    ihave #Hclu : isCluster γ.cl srvClusterN $$ []
    · iunfold srvRaftLogInv at Hsrl
      icases Hsrl with ⟨-, Hco, -⟩
      iunfold srvClusterOk at Hco
      icases Hco with ⟨#H, -⟩
      iexact H
    ihave #HpairC := Hpair
    iunfold srvCIPair at HpairC
    icases HpairC with ⟨%l, %e, #Hl, %hle⟩
    obtain ⟨-, hle, het⟩ := hle
    ihave #HrtCC := HrtC
    iunfold srvRtCert at HrtCC
    icases HrtCC with ⟨%cc, #Hcat, %hc⟩
    have hSH : StorageHoldsHF S σ := by rw [Hσ]; exact hSH0
    have hSb : uint.Z S.base.index' < (uint.nat (metaIdx D) : Int) := by
      have h1 := hSH.1; have h2 := hbci; word
    imod ((hL γ.cl cfg).raftView γw v.w' w S σ l (uint.nat (metaIdx D)) e rtt cc ⊤ CoPset.subseteq_top
        (by word) (by word) hle hSb (by word) hrtt0) $$ [HWw Hclu Hl Hcat] with ⟨HWw, %hclv, -⟩
    · iframe HWw Hclu Hl Hcat
    imod (Robust.catchUp_snapValid γ (metaIdx D) (metaTermOf D) D c (hBootLenB (by rw [← Hσ]; exact hcl)) Hc.1)
      $$ [Hsrl Hpair Hconf] with #Hsv
    · iframe Hsrl Hpair Hconf
    have hB := Robust.bootFixOf_armB (GF := GF) γ.cl S σ (uint.nat (metaIdx D)) (metaTermOf D) rtt
      (SnapshotMetadataM.mk c (metaIdx D) (metaTermOf D)) (by word)
      (by word) hcl (by rw [hW]; exact hin) (by rw [hW]) rfl
      (by rw [← het]; exact hclv)
    rw [hW] at hB
    ihave #Hci' : wal.crashImageR γ.cl S σ $$ []
    · rw [Hσ]; iexact Hci
    ihave #Hbf := hB $$ [Hci' Hpair HrtC Hsv]
    · iframe Hci' Hpair HrtC
      isplitr
      · ipureintro; exact hrtt0
      · iunfold memSnapMade at Hsv; iexact Hsv
    -- the snapshot literal, owned with its conf state at `&cs` (route O, G8), and `SaveSnapshot` on it
    have hcv : c.VotersOutgoing' = [] ∧ c.LearnersNext' = [] ∧ c.AutoLeave' = false := by
      obtain ⟨ms, -, -, -, -, h1, h2, h3⟩ := Hc.1
      exact ⟨h1, h2, h3⟩
    imod (walSnapLit_ownInP «$a0_ptr» «$v0_ptr» «$v1_ptr» cs_ptr (metaIdx D) (metaTermOf D) cs c _ _ ⊤ Hc.2 hcv)
      $$ [«$a0» «$v0» «$v1» cs Hvs Hls] with Hsp
    · iframe
    ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
    · iPkgInit
    wp_apply (hSnapO γw v.w' w S σ «$a0_ptr» cs_ptr ⟨c, metaIdx D, metaTermOf D⟩ hcl) $$ [HWw Hsp]
      as %err ⟨%herr, Hsp, %w1, HWs, %hw1⟩
    · iframe HWw Hsp
    subst herr
    (try wp_auto)
    -- `Save(st, nil)` at the snapshot (`cu.saveSnap`), `Sync()`, `Close()`
    icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
    iStructNamedPrefix Hbw "W"
    (try wp_auto)
    wp_apply ((hL γ.cl cfg).saveSnap γw v.w' w1 S σ «$r0_ptr» _ ⟨c, metaIdx D, metaTermOf D⟩ hcl hstC)
      $$ [HWs] as %err2 ⟨%herr2, -, %w2, HWw, %hw2⟩
    · iframe HWs Hwin Hbf
    subst herr2
    (try wp_auto)
    wp_apply ((hL γ.cl cfg).sync γw v.w' w2 S _) $$ [HWw] as %err3 ⟨%herr3, %w3, HWw, %hw3⟩
    · iframe HWw
    subst herr3
    (try wp_auto)
    have hw1' := hw1 md0 H m hwm
    have hw2' := hw2 md0 _ _ hw1'
    have hw3' := hw3 md0 _ _ hw2'
    subst hw3'
    wp_apply ((hL γ.cl cfg).close γw v.w' md0 _ S _) $$ [HWw] as %err4 ⟨%herr4, HWc⟩
    · iframe HWw
    subst herr4
    (try wp_auto)
    (try dsimp only)
    (try wp_auto)
    -- `&cs` back from the snapshot argument (G8), owned at `1` for raft (`csOwnP_csPtsCC`)
    iunfold walSnapOwnInP at Hsp
    icases Hsp with ⟨%cw, %scw, %cscw, %stw, %piw, %ptw, %usw, -, -, -, -, -, -, -, HcsO, -, -, -, -, %hcw⟩
    obtain ⟨hcwm, -, -, hcws⟩ := hcw
    obtain ⟨wc, hwc⟩ : ∃ wc, cw.confState = some wc := Option.isSome_iff_exists.mp hcws
    rw [hwc]
    iunfold walCsOwnOpt at HcsO
    imod (csOwnP_csPtsCC cs_ptr wc.toCSC cscw ⊤) $$ HcsO with HcsP
    -- `sn := &raftpb.Snapshot{Metadata: &raftpb.SnapshotMetadata{Index: new(ci), Term: new(ciTerm), ConfState: &cs}}`
    rename_i pI
    irename : (pI ↦ metaIdx D) => HIc
    irename «$v0» => Hmd
    generalize «$v0_ptr» = pmd
    irename «$v1» => HTc
    generalize «$v1_ptr» = ptT
    irename «$r0» => Hsnp
    generalize «$r0_ptr» = sn
    ipersist HTc
    ipersist HIc
    ihave %Hpmn := typedPointsto_not_null $$ Hmd
    ihave %Hsnn := typedPointsto_not_null $$ Hsnp
    icases typedPointsto_split _ _ _ $$ Hmd with Hmd
    icases typedPointsto_split _ _ _ $$ Hsnp with Hsnp
    simp only [TypedPointsto.typedPointstoDef]
    icases Hmd with ⟨mstate, mCS, mIdx, mTerm, muf, msc, -⟩
    icases Hsnp with ⟨sstate, sData, sMeta, suf, ssc, -⟩
    ihave Hnil1 : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc raftpb.SnapshotMetadata pmd _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [mstate msc muf Hnil1] with #Hpbm
    · iframe
    ihave Hsm : smOptCC (GF := GF) pmd (DFrac.own 1)
        (some (⟨some wc.toCSC, some (metaIdx D), some (metaTermOf D), []⟩ : SnapMetaC)) $$ [mCS HcsP mIdx mTerm]
    · simp only [smOptCC, smPtsCC, optCell, csOptCC]
      iexists cs_ptr, pI, ptT
      isplitr
      · ipureintro; exact Hpmn
      iframe mCS mIdx mTerm Hpbm HIc HTc
      ileft; iexact HcsP
    ihave Hnil2 : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc raftpb.Snapshot sn _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [sstate ssc suf Hnil2] with #Hpbs
    · iframe
    ihave Hsa : snapOptCC (GF := GF) sn (DFrac.own 1)
        (some (⟨none, some (⟨some wc.toCSC, some (metaIdx D), some (metaTermOf D), []⟩ : SnapMetaC), []⟩ : SnapC))
        $$ [sData sMeta Hsm]
    · simp only [snapOptCC, ownSnapCC, bytesCC, smOptCC]
      iexists slice.nil, pmd
      isplitr
      · ipureintro; exact Hsnn
      iframe sData sMeta Hsm Hpbs
      ipureintro; rfl
    -- `openWALFromSnapshot(cfg, sn)` (`cu.reopen`): the WAL reopened at the read `σB`
    let σB : StorContents := ⟨Robust.catchUpHS σ.hs (uint.nat (metaIdx D)) (metaTermOf D) rtt,
      some (SnapshotM.mk [] ⟨c, metaIdx D, metaTermOf D⟩), ⟨metaTermOf D, metaIdx D⟩, []⟩
    have hlastB : σB = walLastRead (Robust.WalAbs.made md0 (H ++ [σ] ++ [σB]) (H ++ [σ] ++ [σB]).length) :=
      (walLastRead_made (by simp)).symm
    wp_apply ((hL γ.cl cfg).reopen γw _ S σB sn (DFrac.own 1)
        (some (⟨none, some (⟨some wc.toCSC, some (metaIdx D), some (metaTermOf D), []⟩ : SnapMetaC), []⟩ : SnapC))
        v.meta' mid mcid hns hlastB rfl)
      $$ [Hsa HWc] as %wl %hp %esl %sp' %mp' ⟨%Hsp', Hsa, #Hmp', %w4, HWw, #Hhs4, #Hents4, %hw4⟩
    · iframe Hsa HWc Hlg Hmeta
      (try iPkgInit)
    subst Hsp'
    (try wp_auto)
    -- the post: the record rebuilt at the reopened WAL, the catch-up write `[σ, σB]` (or `[σ, σB, σB]`)
    have hw4' : w4 = Robust.WalAbs.made md0 (H ++ [σ] ++ [σB]) (H ++ [σ] ++ [σB]).length ∨
        w4 = Robust.WalAbs.made md0 (H ++ [σ] ++ [σB] ++ [σB]) (H ++ [σ] ++ [σB] ++ [σB]).length := by
      rcases hw4 with h | h
      · exact Or.inl h
      · exact Or.inr (h _ _ _ rfl)
    have hrel : catchUpRelR σ σB w w4 := by
      subst hwm
      rcases hw4' with h | h
      · exact ⟨md0, H, m, [σ, σB], Or.inr (Or.inl rfl), rfl, by rw [h]; simp⟩
      · exact ⟨md0, H, m, [σ, σB, σB], Or.inr (Or.inr rfl), rfl, by rw [h]; simp⟩
    have hlast4 : σB = walLastRead w4 := by
      rcases hw4' with h | h <;> (rw [h]; exact (walLastRead_made (by simp)).symm)
    have hcu : catchUpCommitGe w4 (uint.nat (metaIdx D)) := by
      apply catchUpRelR_commitGe hrel
      simp only [σB, StorContents.b, StorContents.commit]
      rw [Robust.catchUpHS_commit, hW]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    ihave Hbw : (bw ↦ ({ v with w' := wl, st' := hp, ents' := esl, snapshot' := sp', meta' := mp' } :
        bootstrappedWAL) : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
    · iapply typedPointsto_combine _ _ _ Hbwnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave HWOc : WOc γw { v with w' := wl, st' := hp, ents' := esl, snapshot' := sp', meta' := mp' } w4 S
      $$ [HWw Hsa]
    · iapply ((hL γ.cl cfg).split γw _ w4 S).mpr
      iexists σB
      iframe HWw
      isplitl [Hsa]
      · iunfold walRecRowsC
        isplitl [Hsa]
        · iexists (some wc.toCSC); iunfold snapOptCC at Hsa; iexact Hsa
        isplitr
        · iexact Hhs4
        · iexact Hents4
      · ipureintro; exact hlast4
    iapply HΦ
    iframe HBR
    isplitr
    · ipureintro; rfl
    iexists { v with w' := wl, st' := hp, ents' := esl, snapshot' := sp', meta' := mp' }, w4
    iframe Hbw HWOc
    isplitr
    · ipureintro; exact ⟨hcu, rfl, rfl⟩
    iright
    iexists σ, σB
    isplitr
    · ipureintro; exact hrel
    iframe Hbf
    isplitr
    · rw [Hσ]; iexact Hrok
    have hB := Robust.walReadOk_armB (GF := GF) γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ
      (uint.nat (metaIdx D)) (metaTermOf D) rtt ⟨c, metaIdx D, metaTermOf D⟩ (by word) hW.symm
    rw [hW] at hB
    iapply hB
    iframe Hpair HSD
  -- arm A: `Save(st, nil)`, `Sync()`, `wal.st = st`
  rw [decide_eq_true hin]
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iStructNamedPrefix Hbw "W"
  wp_auto
  have hA := Robust.bootFixOf_armA (GF := GF) γ.cl S σ (uint.nat (metaIdx D)) (metaTermOf D) rtt (by word) (by word)
    hcl (by rw [hW]; exact hin)
  rw [hW] at hA
  ihave #Hci' : wal.crashImageR γ.cl S σ $$ []
  · rw [Hσ]; iexact Hci
  ihave #Hbf := hA $$ [Hci' Hpair HrtC]
  · iframe Hci' Hpair HrtC; ipureintro; exact hrtt0
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  -- the open WAL is made (G4), and raft's view at `ci` (`cu.raftView`): its log committed through `ci`
  icases sep_keep_pure ((hL γ.cl cfg).made γw v.w' w S σ) $$ HWw with ⟨HWw, %hwm⟩
  obtain ⟨md, H, m, hwm⟩ := hwm
  ihave #Hclu : isCluster γ.cl srvClusterN $$ []
  · iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hco, -⟩
    iunfold srvClusterOk at Hco
    icases Hco with ⟨#H, -⟩
    iexact H
  iunfold srvCIPair at Hpair
  icases Hpair with ⟨%l, %e, #Hl, %hle⟩
  obtain ⟨-, hle, het⟩ := hle
  iunfold srvRtCert at HrtC
  icases HrtC with ⟨%c, #Hcat, %hc⟩
  have hSH : StorageHoldsHF S σ := by rw [Hσ]; exact hSH0
  have hSb : uint.Z S.base.index' < (uint.nat (metaIdx D) : Int) := by
    have h1 := hSH.1; have h2 := hbci; word
  imod ((hL γ.cl cfg).raftView γw v.w' w S σ l (uint.nat (metaIdx D)) e rtt c ⊤ CoPset.subseteq_top
      (by word) (by word) hle hSb (by word) hrtt0) $$ [HWw Hclu Hl Hcat] with ⟨HWw, -, Hlbw⟩
  · iframe HWw Hclu Hl Hcat
  have hp : plogTermAt S.base S.ents (W64 (uint.nat (metaIdx D) : Int)) = some e.term := by
    rw [hW, ← Robust.plogTermAt_entsFrom S σ.base (metaIdx D) hSH.1 hbci, ← hSH.2.2.1, het]; exact hin
  ispecialize Hlbw $$ %hp
  icases Hlbw with ⟨%fp, %hfp, #Hlb⟩
  have hcomR : σ.commit < uint.nat (Robust.catchUpHS σ.hs (uint.nat (metaIdx D)) (metaTermOf D) rtt).Commit' := by
    rw [hstC]; exact hcl
  wp_apply ((hL γ.cl cfg).saveRaise γw v.w' w S σ «$r0_ptr» _ hcomR) $$ [HWw] as %err ⟨%herr, -, %w1, HWw, %hw1⟩
  · iframe HWw Hwin Hbf
  subst herr
  (try wp_auto)
  wp_apply ((hL γ.cl cfg).sync γw v.w' w1 S _) $$ [HWw] as %err2 ⟨%herr2, %w2, HWw, %hw2⟩
  · iframe HWw
  subst herr2
  (try wp_auto)
  -- the post: the records back, the read `σ'`
  have hw1' := hw1 md H m hwm
  have hw2' := hw2 md _ m hw1'
  have hrel : catchUpRelR σ { σ with hs := Robust.catchUpHS σ.hs (uint.nat (metaIdx D)) (metaTermOf D) rtt } w w2 := ⟨md, H, m, _, Or.inl rfl, hwm, hw2'⟩
  have hcu : catchUpCommitGe w2 (uint.nat (metaIdx D)) := by
    apply catchUpRelR_commitGe hrel
    have h1 := hG1; rw [← Hσ] at h1
    simp only [StorContents.b, StorContents.commit] at h1 ⊢
    rw [hstC]
    exact ⟨h1, Nat.le_refl _⟩
  have hlast : uint.nat (metaIdx D) ≤ σ.last := by
    have := plogTermAt_some_le hbci hin
    unfold StorContents.last StorContents.b; omega
  ihave Hbw : (bw ↦ ({ v with st' := «$r0_ptr» } : bootstrappedWAL) : IProp GF)
    $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave HWOc : WOc γw { v with st' := «$r0_ptr» } w2 S $$ [HWw Hsnap]
  · iapply ((hL γ.cl cfg).split γw _ w2 S).mpr
    iexists { σ with hs := Robust.catchUpHS σ.hs (uint.nat (metaIdx D)) (metaTermOf D) rtt }
    iframe HWw
    isplitl [Hsnap]
    · iunfold walRecRowsC
      isplitl [Hsnap]
      · iexists co; iexact Hsnap
      isplitr
      · iapply walHsIn_hsOptC; iexact Hwin
      · iexact Hents
    · ipureintro; rw [hw2']; exact (walLastRead_made (by simp)).symm
  iapply HΦ
  iframe HBR
  isplitr
  · ipureintro; rfl
  iexists { v with st' := «$r0_ptr» }, w2
  iframe Hbw HWOc
  isplitr
  · ipureintro; exact ⟨hcu, rfl, rfl⟩
  iright
  iexists σ, { σ with hs := Robust.catchUpHS σ.hs (uint.nat (metaIdx D)) (metaTermOf D) rtt }
  isplitr
  · ipureintro; exact hrel
  iframe Hbf
  isplitr
  · rw [Hσ]; iexact Hrok
  iapply (Robust.walReadOk_armA γ.cl _ S σ (uint.nat (metaIdx D)) (metaTermOf D) rtt fp (by word) hcl hlast hfp.1 hfp.2
    hSH.1 hSH.2.2.1)
  iframe Hlb
  rw [Hσ]; iexact Hrok

end c12

end Skel
end etcd_dist
end EtcdGrove
end Perennial
