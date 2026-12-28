/- Lean-first (no Rocq counterpart).

**`bootstrap`'s restart branch at an image, over the restart walk's hypotheses** (theorem A M2, restart walk G3
pieces 2-4, zeldovich-proving-3, 2026-12-11; branch `restartwalk/2026-12-11`). The port of
`bootstrap.wp_restartKeptG` (`robust/BootRestartG.lean`) onto `RestartHyps` (`Ops.lean`, re-cut of 2026-12-11), with
no lens, slot, keep or overlay:
* the WAL's probes are `walR.Exist`/`walR.Unsaved`/`walR.dirW` over the code's handle `CodeW`;
* `bootstrapBackend(cfg, true)` is one call, D1 (`dataR.bootstrapBackend.spec`, kveq), which hides the `.snap.db`
  recovery (so one case, not the kept/recover pair);
* `bootstrapWALFromSnapshot(cfg, backend)` is walked here (`walFromSnapR_wp`): `walR.open.spec`, the open WAL into
  C12's form (`walR.toC.law`), C12 with its catch-up fact (`walCatchUpCU.spec`, walcu), the open WAL's rows after it
  (`walR.rows.law`, raftcrash), the log line and `SetRaftTerm`; the error path's `Close` is not reached (C12 returns
  `nil`);
* the data and member directory probes start at `CodeD`. The snapshotter takes their member handle and gives
  the snapshot handle to backend bootstrap. The WAL branch of `bootstrapCluster` uses the open data store's
  rows for the member-directory probe;
* the rest (`bootstrapStorage`, `Finalize`, the conf state from the backend's members,
  `bootstrapRaft`) over their plain specs, as `wp_restartKeptG`, and `bootRestartG.okRK` for the record.

Defs tier: every callee spec is a hypothesis. -/
module

public import Spec.fmt.ErrorfErr
public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.C12ReadTxReal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootRestartG
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapClusterWithWAL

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

section imgOn
variable [GooseExts]

/-! The image lemmas the walk uses, at `imageRestAtOn` (D1's form, kveq's settled text): they read only its first
three conjuncts, which `imageRestAt` shares (copies of `BootRestartImg.lean`'s and `BootClusterImage.lean`'s). -/

/-- An image's rest buckets but the auth ones (`imageRestAt_rest` at `imageRestAtOn`). -/
theorem walkR.on_rest {γk : KVNames} {bootLog : List EntryM} {i : w64} {L A : List EntryModel}
    {D : backend.Data} (h : imageRestAtOn γk bootLog i L A D) :
    ∃ f : w64 → w64, (leaseTTLsGeReq (kvLeases γk L) f ∧ leaseTTLsMt γk.lt.mt (kvLeases γk L) f) ∧
      ∀ n ∈ mvcc.restBuckets, ¬ auth.authBkts n →
      D.lookup n = (apply.restLeasesWith f (kvLeases γk L).ids (restModel γk.c0 bootLog L)).bk.lookup n :=
  h.2.2.1

theorem walkR.on_present {γk : KVNames} {bootLog : List EntryM} {i : w64} {L A : List EntryModel}
    {D : backend.Data} (h : imageRestAtOn γk bootLog i L A D) (n : GoString) (hn : n ∈ mvcc.restBuckets)
    (hna : ¬ auth.authBkts n)
    (h0 : ((restBoot bootLog).bk.lookup n).isSome) : D.lookup n ≠ none := by
  obtain ⟨f, -, hf⟩ := walkR.on_rest h
  rw [hf n hn hna]
  have := restLeasesWith_present f (kvLeases γk L).ids (restModel γk.c0 bootLog L) n
    (restModel_present γk.c0 bootLog L n h0)
  intro hc; rw [hc] at this; simp at this

theorem walkR.on_withMemBkts {γk : KVNames} {bootLog : List EntryM} {i : w64} {L A : List EntryModel}
    {D : backend.Data} (h : imageRestAtOn γk bootLog i L A D) : bootGo.withMemBkts D = D :=
  bootGo.withMemBkts_of_present D
    (walkR.on_present h _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide)
      (by simp [restBoot, restBootBk]))
    (walkR.on_present h _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide)
      (by simp [restBoot, restBootBk]))
    (walkR.on_present h _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide)
      (by simp [restBoot, restBootBk]))

theorem walkR.on_membersDecode (d : mvcc.KBReal) {γk : KVNames} {bootLog : List EntryM} {i : w64}
    {L A : List EntryModel} {D : backend.Data} (hI : imageRestAtOn γk bootLog i L A D) :
    membership.membersDecode (backend.rbData d.P D) := by
  obtain ⟨f, -, hf⟩ := walkR.on_rest hI
  have hdec := membersDecode_restLeasesWith f (kvLeases γk L).ids _
    (membersDecode_restModel γk.c0 bootLog L)
  have hbk : ∀ n, membership.memberBkts n → (backend.rbData d.P D).lookup n = D.lookup n := fun n hn => by
    rcases hn with rfl | rfl
    · exact rbData_real_lookup d D _ (by simp [mvcc.restBuckets])
    · exact rbData_real_lookup d D _ (by simp [mvcc.restBuckets])
  unfold membership.membersDecode at hdec ⊢
  rw [hbk _ (Or.inl rfl), hbk _ (Or.inr rfl), hf _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide),
    hf _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide)]
  exact hdec

theorem walkR.on_memBkt {γk : KVNames} {boot : List EntryM} {i : w64} {L A : List EntryModel}
    {D : backend.Data} (P : backend.BParams) (himg : imageRestAtOn γk boot i L A D) (n : GoString)
    (hn : n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members") (hRB : P.RB n = true) :
    ((schema.withMemBkts (backend.rbData P D)).lookup n).getD ∅ =
      ((restModel γk.c0 boot L).bk.lookup n).getD ∅ := by
  obtain ⟨f, -, hf⟩ := walkR.on_rest himg
  rw [schema.withMemBkts_lookup, if_pos hn, Option.getD_some]
  unfold backend.bktOf
  rw [backend.rbData_lookup, if_pos hRB]
  have hrest : n ∈ mvcc.restBuckets := by
    rcases hn with rfl | rfl | rfl <;> simp [mvcc.restBuckets]
  have hau : ¬ auth.authBkts n := by
    rcases hn with rfl | rfl | rfl <;> (unfold auth.authBkts; decide)
  have hl : mvcc.leaseName ≠ n := by
    rcases hn with rfl | rfl | rfl <;> decide
  rw [hf n hrest hau, restLeasesWith_lookup_other _ _ _ _ hl]

theorem walkR.on_clusterVerIn {γk : KVNames} {boot : List EntryM} {i : w64} {L A : List EntryModel}
    {D : backend.Data} (P : backend.BParams) (himg : imageRestAtOn γk boot i L A D)
    (hRB : P.RB go!"cluster" = true) (k : Nat)
    (hv : apply.clusterVerIn (schema.withMemBkts (backend.rbData P D))) :
    apply.clusterVerIn (restModelAt γk.c0 boot k L).bk := by
  have h : apply.clusterVerIn (restModel γk.c0 boot L).bk := by
    unfold apply.clusterVerIn backend.bktOf at hv ⊢
    rw [← walkR.on_memBkt P himg _ (by simp) hRB]; exact hv
  exact (clusterVerIn_restModel _ _ L).2 ((clusterVerIn_restModel _ _ L).1 h)

theorem walkR.on_clusterImageOk_mem {γk : KVNames} {boot : List EntryM} {i : w64} {L A : List EntryModel}
    {D : backend.Data} (P : backend.BParams) (himg : imageRestAtOn γk boot i L A D)
    (hRBm : P.RB go!"members" = true) (hRBr : P.RB go!"members_removed" = true)
    (hRBc : P.RB go!"cluster" = true) {ms : GMap w64 apply.MemberM}
    (hok : membership.clusterImageOk (restModel γk.c0 boot L).bk ms) :
    membership.clusterImageOk (schema.withMemBkts (backend.rbData P D)) ms := by
  unfold membership.clusterImageOk membership.memBucketsOk at hok ⊢
  rw [walkR.on_memBkt P himg _ (by simp) hRBm, walkR.on_memBkt P himg _ (by simp) hRBr,
    walkR.on_memBkt P himg _ (by simp) hRBc]
  exact hok

end imgOn

section walk
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **C12 with its catch-up fact** (I-CU, I-W, I-R; with synchronized metadata):
`walCatchUp.spec` (`Ops.lean`) with the catch-up fact `CU w' (metaIdx D)` (the backend's index within the records'
base and commit once the open WAL's rows are read, `walR.rows.law`) and the record's logger and flag unchanged (the
catch-up moves only the handle, hard state, entries, snapshot and metadata, `bootstrap.go:782-846`) in its post. -/
abbrev walCatchUpCU.spec (R : ImgR GF) (W : RestartWI GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (BR : GName → GoInterface → backend.Data → IProp GF)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (MR : GName → GoInterface → backend.Data → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) : Prop :=
  ∀ (bw : Loc) (v : bootstrappedWAL)
    (γw γd γf : GName) (w : Robust.WalAbs) (S : RaftState) (be : GoInterface) (D : backend.Data) (r : Option Nat) (mid mcid : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      bw ↦ v ∗ WOc γw v w S ∗ □ W.sdAt γw γd γf ∗
      v.meta' ↦□ snapshotMetadata.mk mid mcid ∗ ⌜walMetaAt w mid mcid⌝ ∗ □ wal.crashImageR γ.cl S (walLastRead w) ∗
      □ walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) (walLastRead w) ∗
      □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ ⌜(walLastRead w).b ≤ uint.nat (metaIdx D)⌝ ∗ BR γd be D ∗ MR γd be D ∗ RestartTmp.dbCert γ r D ∗
      □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx D)) ∗ ⌜cfg.UnsafeNoFsync' = false⌝ ∗
      ⌜∀ n, r = some n → n ≤ (walLastRead w).commit⌝ ∗
      ⌜γ.cl.bootLen ≤ (walLastRead w).commit⌝ }}
    (App (App (Val (bw @!! go.GoType.PointerType bootstrappedWAL.ty @!! go!"catchUpWithBackend")) (Val #cfg))
      (Val #be))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ BR γd be D ∗
      ∃ (v' : bootstrappedWAL) (w' : Robust.WalAbs), bw ↦ v' ∗ WOc γw v' w' S ∗
        v'.meta' ↦□ snapshotMetadata.mk mid mcid ∗ ⌜walMetaAt w' mid mcid⌝ ∗
        ⌜CU w' (metaIdx D) ∧ v'.lg' = v.lg' ∧ v'.haveWAL' = v.haveWAL'⌝ ∗
        (⌜w' = w⌝ ∨ ∃ σ0 σ' : StorContents, ⌜CR σ0 σ' w w'⌝ ∗ Robust.bootFixOf γ.cl S σ' ∗
          walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ0 ∗
          walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ') }}

/-- `p.GetCommit()` of a hard state that may be `nil` (copy of `WalRestartBoot.lean`'s private lemma). -/
theorem walkR.getCommit_hsOpt (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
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

/-- `p.GetTerm()` of a hard state that may be `nil` (copy of `WalRestartBoot.lean`'s private lemma). -/
theorem walkR.getTerm_hsOpt (hGT : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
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

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
/-- **`bootstrapWALFromSnapshot(cfg, backend)` at a restart** (I-W, I-R, I-CU; `bootstrap.go:695-737`): from D1's
record (the snapshot argument certified, the backend's rows, C12's inputs) and the code's WAL handle, the open WAL
(`walR.open.spec`), into C12's form (`walR.toC.law`), caught up (`walCatchUpCU.spec`), its rows read
(`walR.rows.law`); not forcing a new cluster (R8), the log line, the raft term set (`SetRaftTerm`). Post: the record at
the caught-up value `v`, the backend's rows at the hard state's term, the open WAL's rows (`wal.restartOkL`, the
area's share, `walRecRows`, the read's facts at the backend index) and the hand-off form `WOh`. -/
theorem walFromSnapR_wp [inj : go.BasicIntoValInj]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions] (R : ImgR GF) (W : RestartWI GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop) (CU : Robust.WalAbs → w64 → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (γ : SrvRaft)
    (hOpen : walR.open.spec R W cfg) (hToC : walR.toC.law R W WOc γ.cl cfg id)
    (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
      Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ)
    (hRows : walR.rows.law W WOc CU cfg id γ.cl)
    (hBCS : bcsSlotCallees (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hIDStrP : types.ID.String.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hGCh : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hGTh : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    (hf : cfg.ForceNewCluster' = false) (hns : cfg.UnsafeNoFsync' = false)
    (N : Nat) (bkl : Loc) (bk : bootstrappedBackend) (so : Option SnapC) (γw γd γf : GName) (r : Option Nat)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data) (i0 : Fs.Ino) (Hp : IProp GF) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) {rd : Bool}
    (hbd : bootBackendDataR γA Dn) (hm0 : γA.m0.1 = metaIdx Dn)
    (hdec : membership.membersDecode (backend.rbData d.P Dn))
    (hshape : recoveredSnapShape so) (hso : uint.nat (snapPairOf (so.map SnapC.model)).1 ≤ uint.nat (metaIdx Dn))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bkl ↦ bk ∗ snapOptCC bk.snapshot' (DFrac.own 1) so ∗
        □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
        R.CodeW hG.goose_localGS γw γf ∗ □ W.sdAt γw γd γf ∗
        bootBackendRowsRX cfg bk γA cil d γ.cl Hp Lk rd ∗
        bootBackendNewIn γ.cl N γA d Dn (some i0) (Ir := Ir) (Pr := Pr) (Hk := Hk) ∗
        bootMetaAtRT0 γA d.γB d.P d.be bk.be' ∗ □ RestartTmp.dbCert γ r Dn ∗
        (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j ∨ ImgR.NRB R hG.goose_localGS γf) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗
        □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx Dn)) }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
    {{ (bw : Loc), RET (PairV #bw #(GoInterface.nil));
        ∃ (v : bootstrappedWAL) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (cid : w64),
          bw ↦ v ∗ ⌜v.lg' = cfg.Logger' ∧ v.haveWAL' = true⌝ ∗ bkl ↦ bk ∗
          bootBackendRowsRAtX cfg bk γA cil d γ.cl σ.hs.Term' Hp Lk rd ∗
          bootBackendNewIn γ.cl N γA d Dn (some i0) (Ir := Ir) (Pr := Pr) (Hk := Hk) ∗
          wal.restartOkL cfg id cid v.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗ walRecRows id cid σ v ∗
          ⌜walReadFacts σ ∧ (σ.b = 0 → σ.base.term' = W64 0) ∧ σ.b ≤ uint.nat (metaIdx Dn) ∧
            uint.nat (metaIdx Dn) ≤ σ.commit ∧ (uint.nat (metaIdx Dn) = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
            γ.cl.bootLen ≤ σ.commit⌝ ∗
          W.WOh γw v.w' h σ Hs (metaIdx Dn) ∗ srvRtCert γ.cl (metaIdx Dn) σ.hs.Term' }} := by
  wp_start as ⟨#Hlg, Hbp, Hsnap, Hcert, Hcw, #Hsdw, Hrows, Hnew, #HMR, #Hdb, #Hprov, #Hsrl, HSD⟩
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Hclu : isCluster γ.cl srvClusterN $$ []
  · iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hco, -⟩
    iunfold srvClusterOk at Hco
    icases Hco with ⟨#H, -⟩
    iexact H
  wp_auto_lc 2
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  -- (I-S; ledger "T3 restart consumer", "The open's flag") the open's flag from the provenance: `nr = true` at its
  -- non-return arm `NRB`, where the open does not return; at `nr = false` the WLb-only bound
  ihave Hnr : iprop(∃ nr : Bool, (if nr then ImgR.NRB R hG.goose_localGS γf else True) ∗
      □ (⌜nr = false⌝ → □ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j)) $$ []
  · rcases r with _ | j
    · iexists false
      isplitr
      · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      · iintro !> - !> %j %hj
        cases hj
    · icases Hprov $$ %j %rfl with (#Hw | #Hn)
      · iexists false
        isplitr
        · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
        · iintro !> - !> %j' %hj'
          cases hj'
          iexact Hw
      · iexists true
        isplitl
        · simp only [↓reduceIte]; iexact Hn
        · iintro !> %h
          cases h
  icases Hnr with ⟨%nr, Hnrw, #Hnri⟩
  -- `openWALFromSnapshot(cfg, be.snapshot)`
  wp_apply (hOpen γw γf bk.snapshot' (DFrac.own 1) so nr hns) $$ [Hsnap Hcw Hcert Hnrw]
    as %w %hp %esl %sp' %mp ⟨%Hsp, %Hnrf, Hsnap, %md, HWO, HrdR⟩
  · iframe Hlg Hsnap Hcw Hcert Hnrw
  subst Hsp
  ihave #Hprov' := Hnri $$ %Hnrf
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  have hhist : (↑walHistKN : CoPset) ⊆ ⊤ ∖ ↑walStoreRN := by
    have hd : (↑walHistKN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => hd p ⟨hp, hn⟩⟩
  imod (hToC ⊤ γw γd γf w hp esl bk.snapshot' mp so r md CoPset.subseteq_top CoPset.subseteq_top hhist hshape)
      $$ [HWO HrdR Hsnap Hnc Hlc1] with ⟨Hnc, %wa, %S, %cid0, HWc, #Hmp, %hmd, %hboot, %hG3, #HcI, #HrO, %Hbase⟩
  · iframe Hsdw HWO HrdR Hsnap Hnc Hlc1 Hclu Hprov'
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  (try wp_auto)
  -- `bwal.catchUpWithBackend(cfg, be.be)`: borrow `realBRAt` from `Hrows ∗ Hnew`, get it back intact
  icases borrowBR_realAt cfg γ.cl N γd bk γA cil d Dn (some i0) Hp Lk Ir hbd hm0 hdec Pr Hk $$ [Hrows Hnew]
    with ⟨%k0, HBR, HretBR⟩
  · iframe Hrows Hnew
  wp_apply (hCU (fun γd be D => realBRAt γA d (mvcc.api.mvccW d.gx)
        (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) k0 Lk γd be D Pr) (realMRAt γA d)
      (mrReadTx_realAt γA d _ _ k0 Lk Pr) (bcsBuild_realAt hBCS γA d _ _ k0 Lk Pr)
      «$r0_ptr» (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) γw γd γf wa S bk.be'
      Dn r id cid0) $$ [«$r0» HWc HcI HrO Hsrl HBR HSD]
    as %err ⟨%Herr, HBR, %v', %w', Hbw, HWc, #Hmp', %hmd', %Hcu, -⟩
  · iframe «$r0» HWc HcI HrO Hsrl HBR Hlg Hdb HSD Hsdw
    isplitr
    · iexact Hmp
    isplitr
    · ipureintro; exact hmd
    isplitr
    · ipureintro; exact Nat.le_trans Hbase hso
    isplitl
    · iunfold realMRAt; iexact HMR
    isplitr
    · ipureintro; exact hns
    isplitr
    · ipureintro; exact hG3
    ipureintro; exact hboot
  subst Herr
  obtain ⟨Hcu, Hvlg, Hvhw⟩ := Hcu
  simp only at Hvlg Hvhw
  icases HretBR $$ HBR with ⟨Hrows, Hnew⟩
  iunfold bootBackendRowsRX at Hrows
  iNamed Hrows
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod (hRows ⊤ γw v' w' S (metaIdx Dn) cid0 CoPset.subseteq_top CoPset.subseteq_top Hcu)
    $$ [HWc Hnc Hlc2] with ⟨Hnc, %h, %σ, %Hs, %cid, HrOk, Harea, HRR, %Hσ, HWOh, #HrtC⟩
  · iframe HWc Hmp' Hnc Hlc2 Hclu
    ipureintro; exact hmd'
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  (try wp_auto)
  -- not forcing a new cluster: the log line
  rw [hf]
  (try wp_auto)
  iStructNamedPrefix Hmp "M"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iStructNamedPrefix Hbw "W"
  iunfold walRecRows at HRR
  icases HRR with ⟨Hsn, #Hmeta, #Hst, #Hez⟩
  (try wp_auto)
  wp_apply (hIDStrP cid0) as %s1 -
  wp_apply hStr as %f1 -
  try (· iframe #)
  try wp_auto
  wp_apply (hIDStrP id) as %s2 -
  wp_apply hStr as %f2 -
  try (· iframe #)
  try wp_auto
  wp_apply (walkR.getCommit_hsOpt hGCh v'.st' σ.hs) $$ []
  · iexact Hst
  try wp_auto
  wp_apply hU64 as %f3 -
  try (· iframe #)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  try wp_auto
  wp_apply hInfo
  try (· iframe #)
  try wp_auto
  -- `be.ci.SetRaftTerm(bwal.st.GetTerm())`
  wp_apply (walkR.getTerm_hsOpt hGTh v'.st' σ.hs) $$ []
  · iexact Hst
  try wp_auto
  rw [Hci]
  try wp_auto
  ihave #Hmono : iprop(□ (∀ k : w64, ∀ t : w64, srvCIP (GF := GF) γ.cl γA.reg γA.dn k t (W64 0) -∗
      srvCIP γ.cl γA.reg γA.dn k t (rtMax (W64 0) σ.hs.Term'))) $$ []
  · iintro !> %k' %t Hp
    iapply srvCIP_rt0_mono $$ Hp
  wp_apply (hSRT cil γA.ci (srvCIP γ.cl γA.reg γA.dn) (W64 0) σ.hs.Term') $$ [Hrt] as Hrt
  · iframe HisCI Hrt Hmono
  try wp_auto
  ihave Hrt : ciRaftTerm γA.ci σ.hs.Term' $$ [Hrt]
  · rw [rtMax_zero_left]; iexact Hrt
  -- the records back
  ihave Hbw : («$r0_ptr» ↦ v' : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hbp : (bkl ↦ bk : IProp GF) $$ [BbeHooks Bbe Bci BbeExist Bsnapshot]
  · iapply typedPointsto_combine _ _ _ Hbpnn
    simp only [TypedPointsto.typedPointstoDef, Hci]
    iframe
  iapply HΦ
  iexists v', h, σ, Hs, cid
  iframe Hbw Hbp Hnew HrOk Harea HWOh HrtC
  isplitr
  · ipureintro; exact ⟨Hvlg, Hvhw⟩
  isplitl [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
  · iunfold bootBackendRowsRAtX
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  isplitl [Hsn]
  · iunfold walRecRows
    iframe Hsn Hmeta Hst Hez
  ipureintro; exact Hσ

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
/-- **`bootstrapWALFromSnapshot(cfg, backend)` at split-share `applyThreadQ ... q`**
(selected-owner restart port: twin of `walFromSnapR_wp` consuming `bootBackendRowsRXQ ... q` and
`bootMetaAtRT0Q ... q` via `borrowBR_realAtQ`, `mrReadTx_realAtQ`, `bcsBuild_realAtQ`, and returning
`bootBackendRowsRAtXQ ... q`). -/
theorem walFromSnapR_wpQ [inj : go.BasicIntoValInj]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions] (R : ImgR GF) (W : RestartWI GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop) (CU : Robust.WalAbs → w64 → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (γ : SrvRaft)
    (hOpen : walR.open.spec R W cfg) (hToC : walR.toC.law R W WOc γ.cl cfg id)
    (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
      Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ)
    (hRows : walR.rows.law W WOc CU cfg id γ.cl)
    (hBCS : bcsSlotCallees (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hIDStrP : types.ID.String.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hGCh : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hGTh : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    (hf : cfg.ForceNewCluster' = false) (hns : cfg.UnsafeNoFsync' = false)
    (N : Nat) (bkl : Loc) (bk : bootstrappedBackend) (so : Option SnapC) (γw γd γf : GName) (r : Option Nat)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data) (i0 : Fs.Ino) (Hp : IProp GF) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) {rd : Bool}
    (hbd : bootBackendDataR γA Dn) (hm0 : γA.m0.1 = metaIdx Dn)
    (hdec : membership.membersDecode (backend.rbData d.P Dn))
    (hshape : recoveredSnapShape so) (hso : uint.nat (snapPairOf (so.map SnapC.model)).1 ≤ uint.nat (metaIdx Dn))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bkl ↦ bk ∗ snapOptCC bk.snapshot' (DFrac.own 1) so ∗
        □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
        R.CodeW hG.goose_localGS γw γf ∗ □ W.sdAt γw γd γf ∗
        bootBackendRowsRXQ cfg bk γA q cil d γ.cl Hp Lk rd ∗
        bootBackendNewIn γ.cl N γA d Dn (some i0) (Ir := Ir) (Pr := Pr) (Hk := Hk) ∗
        bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗ □ RestartTmp.dbCert γ r Dn ∗
        (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j ∨ ImgR.NRB R hG.goose_localGS γf) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗
        □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx Dn)) }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
    {{ (bw : Loc), RET (PairV #bw #(GoInterface.nil));
        ∃ (v : bootstrappedWAL) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (cid : w64),
          bw ↦ v ∗ ⌜v.lg' = cfg.Logger' ∧ v.haveWAL' = true⌝ ∗ bkl ↦ bk ∗
          bootBackendRowsRAtXQ cfg bk γA q cil d γ.cl σ.hs.Term' Hp Lk rd ∗
          bootBackendNewIn γ.cl N γA d Dn (some i0) (Ir := Ir) (Pr := Pr) (Hk := Hk) ∗
          wal.restartOkL cfg id cid v.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗ walRecRows id cid σ v ∗
          ⌜walReadFacts σ ∧ (σ.b = 0 → σ.base.term' = W64 0) ∧ σ.b ≤ uint.nat (metaIdx Dn) ∧
            uint.nat (metaIdx Dn) ≤ σ.commit ∧ (uint.nat (metaIdx Dn) = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
            γ.cl.bootLen ≤ σ.commit⌝ ∗
          W.WOh γw v.w' h σ Hs (metaIdx Dn) ∗ srvRtCert γ.cl (metaIdx Dn) σ.hs.Term' }} := by
  wp_start as ⟨#Hlg, Hbp, Hsnap, Hcert, Hcw, #Hsdw, Hrows, Hnew, #HMR, #Hdb, #Hprov, #Hsrl, HSD⟩
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Hclu : isCluster γ.cl srvClusterN $$ []
  · iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hco, -⟩
    iunfold srvClusterOk at Hco
    icases Hco with ⟨#H, -⟩
    iexact H
  wp_auto_lc 2
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  ihave Hnr : iprop(∃ nr : Bool, (if nr then ImgR.NRB R hG.goose_localGS γf else True) ∗
      □ (⌜nr = false⌝ → □ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j)) $$ []
  · rcases r with _ | j
    · iexists false
      isplitr
      · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      · iintro !> - !> %j %hj
        cases hj
    · icases Hprov $$ %j %rfl with (#Hw | #Hn)
      · iexists false
        isplitr
        · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
        · iintro !> - !> %j' %hj'
          cases hj'
          iexact Hw
      · iexists true
        isplitl
        · simp only [↓reduceIte]; iexact Hn
        · iintro !> %h
          cases h
  icases Hnr with ⟨%nr, Hnrw, #Hnri⟩
  wp_apply (hOpen γw γf bk.snapshot' (DFrac.own 1) so nr hns) $$ [Hsnap Hcw Hcert Hnrw]
    as %w %hp %esl %sp' %mp ⟨%Hsp, %Hnrf, Hsnap, %md, HWO, HrdR⟩
  · iframe Hlg Hsnap Hcw Hcert Hnrw
  subst Hsp
  ihave #Hprov' := Hnri $$ %Hnrf
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  have hhist : (↑walHistKN : CoPset) ⊆ ⊤ ∖ ↑walStoreRN := by
    have hd : (↑walHistKN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => hd p ⟨hp, hn⟩⟩
  imod (hToC ⊤ γw γd γf w hp esl bk.snapshot' mp so r md CoPset.subseteq_top CoPset.subseteq_top hhist hshape)
      $$ [HWO HrdR Hsnap Hnc Hlc1] with ⟨Hnc, %wa, %S, %cid0, HWc, #Hmp, %hmd, %hboot, %hG3, #HcI, #HrO, %Hbase⟩
  · iframe Hsdw HWO HrdR Hsnap Hnc Hlc1 Hclu Hprov'
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  (try wp_auto)
  -- `bwal.catchUpWithBackend(cfg, be.be)`: borrow `realBRAtQ` from `Hrows ∗ Hnew`, get it back intact
  icases borrowBR_realAtQ cfg γ.cl N γd bk γA q cil d Dn (some i0) Hp Lk Ir hbd hm0 hdec Pr Hk $$ [Hrows Hnew]
    with ⟨%k0, HBR, HretBR⟩
  · iframe Hrows Hnew
  wp_apply (hCU (fun γd be D => realBRAtQ γA q d (mvcc.api.mvccW d.gx)
        (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) k0 Lk γd be D Pr) (realMRAtQ γA d)
      (mrReadTx_realAtQ γA q d _ _ k0 Lk Pr) (bcsBuild_realAtQ hBCS γA q d _ _ k0 Lk Pr)
      «$r0_ptr» (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) γw γd γf wa S bk.be'
      Dn r id cid0) $$ [«$r0» HWc HcI HrO Hsrl HBR HSD]
    as %err ⟨%Herr, HBR, %v', %w', Hbw, HWc, #Hmp', %hmd', %Hcu, -⟩
  · iframe «$r0» HWc HcI HrO Hsrl HBR Hlg Hdb HSD Hsdw
    isplitr
    · iexact Hmp
    isplitr
    · ipureintro; exact hmd
    isplitr
    · ipureintro; exact Nat.le_trans Hbase hso
    isplitl
    · iunfold realMRAtQ; iexact HMR
    isplitr
    · ipureintro; exact hns
    isplitr
    · ipureintro; exact hG3
    ipureintro; exact hboot
  subst Herr
  obtain ⟨Hcu, Hvlg, Hvhw⟩ := Hcu
  simp only at Hvlg Hvhw
  icases HretBR $$ HBR with ⟨Hrows, Hnew⟩
  iunfold bootBackendRowsRXQ at Hrows
  iNamed Hrows
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod (hRows ⊤ γw v' w' S (metaIdx Dn) cid0 CoPset.subseteq_top CoPset.subseteq_top Hcu)
    $$ [HWc Hnc Hlc2] with ⟨Hnc, %h, %σ, %Hs, %cid, HrOk, Harea, HRR, %Hσ, HWOh, #HrtC⟩
  · iframe HWc Hmp' Hnc Hlc2 Hclu
    ipureintro; exact hmd'
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  (try wp_auto)
  rw [hf]
  (try wp_auto)
  iStructNamedPrefix Hmp "M"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iStructNamedPrefix Hbw "W"
  iunfold walRecRows at HRR
  icases HRR with ⟨Hsn, #Hmeta, #Hst, #Hez⟩
  (try wp_auto)
  wp_apply (hIDStrP cid0) as %s1 -
  wp_apply hStr as %f1 -
  try (· iframe #)
  try wp_auto
  wp_apply (hIDStrP id) as %s2 -
  wp_apply hStr as %f2 -
  try (· iframe #)
  try wp_auto
  wp_apply (walkR.getCommit_hsOpt hGCh v'.st' σ.hs) $$ []
  · iexact Hst
  try wp_auto
  wp_apply hU64 as %f3 -
  try (· iframe #)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  try wp_auto
  wp_apply hInfo
  try (· iframe #)
  try wp_auto
  wp_apply (walkR.getTerm_hsOpt hGTh v'.st' σ.hs) $$ []
  · iexact Hst
  try wp_auto
  rw [Hci]
  try wp_auto
  ihave #Hmono : iprop(□ (∀ k : w64, ∀ t : w64, srvCIP (GF := GF) γ.cl γA.reg γA.dn k t (W64 0) -∗
      srvCIP γ.cl γA.reg γA.dn k t (rtMax (W64 0) σ.hs.Term'))) $$ []
  · iintro !> %k' %t Hp
    iapply srvCIP_rt0_mono $$ Hp
  wp_apply (hSRT cil γA.ci (srvCIP γ.cl γA.reg γA.dn) (W64 0) σ.hs.Term') $$ [Hrt] as Hrt
  · iframe HisCI Hrt Hmono
  try wp_auto
  ihave Hrt : ciRaftTerm γA.ci σ.hs.Term' $$ [Hrt]
  · rw [rtMax_zero_left]; iexact Hrt
  ihave Hbw : («$r0_ptr» ↦ v' : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hbp : (bkl ↦ bk : IProp GF) $$ [BbeHooks Bbe Bci BbeExist Bsnapshot]
  · iapply typedPointsto_combine _ _ _ Hbpnn
    simp only [TypedPointsto.typedPointstoDef, Hci]
    iframe
  iapply HΦ
  iexists v', h, σ, Hs, cid
  iframe Hbw Hbp Hnew HrOk Harea HWOh HrtC
  isplitr
  · ipureintro; exact ⟨Hvlg, Hvhw⟩
  isplitl [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
  · iunfold bootBackendRowsRAtXQ
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  isplitl [Hsn]
  · iunfold walRecRows
    iframe Hsn Hmeta Hst Hez
  ipureintro; exact Hσ

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
/-- **`bootstrapWALFromSnapshot(cfg, backend)` at `ciSaved gBoot` + `bootSeal gBoot` + generic `TM`**:
consumes `walR.rows.law`'s `srvRtCert γ.cl (metaIdx Dn) σ.hs.Term'` and `bootSeal gBoot (metaIdx Dn)`
at the actual `be.ci.SetRaftTerm(bwal.st.GetTerm())` via `wp_boot_setRaftTerm`, returning
`bootBackendRowsRAtXQS ... gBoot TM ... σ.hs.Term'` (preserving the same `gBoot` and `bootSeal`). -/
theorem walFromSnapR_wpQS [inj : go.BasicIntoValInj]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions] (R : ImgR GF) (W : RestartWI GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop) (CU : Robust.WalAbs → w64 → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (γ : SrvRaft)
    (hOpen : walR.open.spec R W cfg) (hToC : walR.toC.law R W WOc γ.cl cfg id)
    (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
      Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ)
    (hRows : walR.rows.law W WOc CU cfg id γ.cl)
    (hBCS : bcsSlotCallees (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hIDStrP : types.ID.String.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hGCh : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hGTh : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    (hf : cfg.ForceNewCluster' = false) (hns : cfg.UnsafeNoFsync' = false)
    (N : Nat) (bkl : Loc) (bk : bootstrappedBackend) (so : Option SnapC) (γw γd γf : GName) (r : Option Nat)
    (gBoot : GName)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data) (i0 : Fs.Ino) (Hp : IProp GF) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF)
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True)) {rd : Bool}
    (hbd : bootBackendDataR γA Dn) (hm0 : γA.m0.1 = metaIdx Dn)
    (hdec : membership.membersDecode (backend.rbData d.P Dn))
    (hshape : recoveredSnapShape so) (hso : uint.nat (snapPairOf (so.map SnapC.model)).1 ≤ uint.nat (metaIdx Dn))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bkl ↦ bk ∗ snapOptCC bk.snapshot' (DFrac.own 1) so ∗
        □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
        R.CodeW hG.goose_localGS γw γf ∗ □ W.sdAt γw γd γf ∗
        bootBackendRowsRXQS cfg bk gBoot TM γA q cil d γ.cl Hp Lk rd ∗
        bootBackendNewInQTM TM N γA d Dn (some i0) (Ir := Ir) (Q := Q) (Pr := Pr) (Hk := Hk) ∗
        bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗ □ RestartTmp.dbCert γ r Dn ∗
        (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j ∨ ImgR.NRB R hG.goose_localGS γf) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗
        □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx Dn)) }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
    {{ (bw : Loc), RET (PairV #bw #(GoInterface.nil));
        ∃ (v : bootstrappedWAL) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (cid : w64),
          bw ↦ v ∗ ⌜v.lg' = cfg.Logger' ∧ v.haveWAL' = true⌝ ∗ bkl ↦ bk ∗
          bootBackendRowsRAtXQS cfg bk gBoot TM γA q cil d γ.cl σ.hs.Term' Hp Lk rd ∗
          bootBackendNewInQTM TM N γA d Dn (some i0) (Ir := Ir) (Q := Q) (Pr := Pr) (Hk := Hk) ∗
          wal.restartOkL cfg id cid v.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗ walRecRows id cid σ v ∗
          ⌜walReadFacts σ ∧ (σ.b = 0 → σ.base.term' = W64 0) ∧ σ.b ≤ uint.nat (metaIdx Dn) ∧
            uint.nat (metaIdx Dn) ≤ σ.commit ∧ (uint.nat (metaIdx Dn) = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
            γ.cl.bootLen ≤ σ.commit⌝ ∗
          W.WOh γw v.w' h σ Hs (metaIdx Dn) ∗ srvRtCert γ.cl (metaIdx Dn) σ.hs.Term' }} := by
  wp_start as ⟨#Hlg, Hbp, Hsnap, Hcert, Hcw, #Hsdw, Hrows, Hnew, #HMR, #Hdb, #Hprov, #Hsrl, HSD⟩
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Hclu : isCluster γ.cl srvClusterN $$ []
  · iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hco, -⟩
    iunfold srvClusterOk at Hco
    icases Hco with ⟨#H, -⟩
    iexact H
  wp_auto_lc 2
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  ihave Hnr : iprop(∃ nr : Bool, (if nr then ImgR.NRB R hG.goose_localGS γf else True) ∗
      □ (⌜nr = false⌝ → □ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j)) $$ []
  · rcases r with _ | j
    · iexists false
      isplitr
      · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      · iintro !> - !> %j %hj
        cases hj
    · icases Hprov $$ %j %rfl with (#Hw | #Hn)
      · iexists false
        isplitr
        · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
        · iintro !> - !> %j' %hj'
          cases hj'
          iexact Hw
      · iexists true
        isplitl
        · simp only [↓reduceIte]; iexact Hn
        · iintro !> %h
          cases h
  icases Hnr with ⟨%nr, Hnrw, #Hnri⟩
  wp_apply (hOpen γw γf bk.snapshot' (DFrac.own 1) so nr hns) $$ [Hsnap Hcw Hcert Hnrw]
    as %w %hp %esl %sp' %mp ⟨%Hsp, %Hnrf, Hsnap, %md, HWO, HrdR⟩
  · iframe Hlg Hsnap Hcw Hcert Hnrw
  subst Hsp
  ihave #Hprov' := Hnri $$ %Hnrf
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  have hhist : (↑walHistKN : CoPset) ⊆ ⊤ ∖ ↑walStoreRN := by
    have hd : (↑walHistKN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => hd p ⟨hp, hn⟩⟩
  imod (hToC ⊤ γw γd γf w hp esl bk.snapshot' mp so r md CoPset.subseteq_top CoPset.subseteq_top hhist hshape)
      $$ [HWO HrdR Hsnap Hnc Hlc1] with ⟨Hnc, %wa, %S, %cid0, HWc, #Hmp, %hmd, %hboot, %hG3, #HcI, #HrO, %Hbase⟩
  · iframe Hsdw HWO HrdR Hsnap Hnc Hlc1 Hclu Hprov'
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  (try wp_auto)
  -- `bwal.catchUpWithBackend(cfg, be.be)`: borrow `realBRAtQ` from `Hrows ∗ Hnew`, get it back intact
  icases borrowBR_realAtQS cfg γ.cl gBoot TM N γd bk γA q cil d Dn (some i0) Hp Lk Ir Q hbd hm0 hdec Pr Hk $$ [Hrows Hnew]
    with ⟨%k0, HBR, HretBR⟩
  · iframe Hrows Hnew
  wp_apply (hCU (fun γd be D => realBRAtQ γA q d (mvcc.api.mvccW d.gx)
        (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (Q d.γB))) k0 Lk γd be D Pr) (realMRAtQ γA d)
      (mrReadTx_realAtQ γA q d _ _ k0 Lk Pr) (bcsBuild_realAtQ hBCS γA q d _ _ k0 Lk Pr)
      «$r0_ptr» (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) γw γd γf wa S bk.be'
      Dn r id cid0) $$ [«$r0» HWc HcI HrO Hsrl HBR HSD]
    as %err ⟨%Herr, HBR, %v', %w', Hbw, HWc, #Hmp', %hmd', %Hcu, -⟩
  · iframe «$r0» HWc HcI HrO Hsrl HBR Hlg Hdb HSD Hsdw
    isplitr
    · iexact Hmp
    isplitr
    · ipureintro; exact hmd
    isplitr
    · ipureintro; exact Nat.le_trans Hbase hso
    isplitl
    · iunfold realMRAtQ; iexact HMR
    isplitr
    · ipureintro; exact hns
    isplitr
    · ipureintro; exact hG3
    ipureintro; exact hboot
  subst Herr
  obtain ⟨Hcu, Hvlg, Hvhw⟩ := Hcu
  simp only at Hvlg Hvhw
  icases HretBR $$ HBR with ⟨Hrows, Hnew⟩
  iunfold bootBackendRowsRXQS at Hrows
  iNamed Hrows
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod (hRows ⊤ γw v' w' S (metaIdx Dn) cid0 CoPset.subseteq_top CoPset.subseteq_top Hcu)
    $$ [HWc Hnc Hlc2] with ⟨Hnc, %h, %σ, %Hs, %cid, HrOk, Harea, HRR, %Hσ, HWOh, #HrtC⟩
  · iframe HWc Hmp' Hnc Hlc2 Hclu
    ipureintro; exact hmd'
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  (try wp_auto)
  rw [hf]
  (try wp_auto)
  iStructNamedPrefix Hmp "M"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iStructNamedPrefix Hbw "W"
  iunfold walRecRows at HRR
  icases HRR with ⟨Hsn, #Hmeta, #Hst, #Hez⟩
  (try wp_auto)
  wp_apply (hIDStrP cid0) as %s1 -
  wp_apply hStr as %f1 -
  try (· iframe #)
  try wp_auto
  wp_apply (hIDStrP id) as %s2 -
  wp_apply hStr as %f2 -
  try (· iframe #)
  try wp_auto
  wp_apply (walkR.getCommit_hsOpt hGCh v'.st' σ.hs) $$ []
  · iexact Hst
  try wp_auto
  wp_apply hU64 as %f3 -
  try (· iframe #)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  try wp_auto
  wp_apply hInfo
  try (· iframe #)
  try wp_auto
  -- Actual restart boot `be.ci.SetRaftTerm(bwal.st.GetTerm())`, consuming `HrtC` and `Hseal` via `wp_boot_setRaftTerm`
  wp_apply (walkR.getTerm_hsOpt hGTh v'.st' σ.hs) $$ []
  · iexact Hst
  try wp_auto
  rw [Hci]
  try wp_auto
  wp_apply (wp_boot_setRaftTerm gBoot hSRT γ.cl γA cil (metaIdx Dn) σ.hs.Term') $$ [Hrt] as Hrt
  · iframe HisCI Hrt HrtC
    rw [← hm0]; iexact Hseal
  try wp_auto
  ihave Hbw : («$r0_ptr» ↦ v' : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hbp : (bkl ↦ bk : IProp GF) $$ [BbeHooks Bbe Bci BbeExist Bsnapshot]
  · iapply typedPointsto_combine _ _ _ Hbpnn
    simp only [TypedPointsto.typedPointstoDef, Hci]
    iframe
  iapply HΦ
  iexists v', h, σ, Hs, cid
  iframe Hbw Hbp Hnew HrOk Harea HWOh HrtC
  isplitr
  · ipureintro; exact ⟨Hvlg, Hvhw⟩
  isplitl [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
  · iunfold bootBackendRowsRAtXQS
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hseal Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  isplitl [Hsn]
  · iunfold walRecRows
    iframe Hsn Hmeta Hst Hez
  ipureintro; exact Hσ

end walk

section walkMain
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [MemStorReg GF]

/-- I-W. After opening an existing WAL, bootstrapStorage only constructs the record. -/
abbrev walkR.storage : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bkl wl c : Loc), wl ≠ null →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ True }}
      (App (App (App (App (Val (@! bootstrapStorage)) (Val #cfg)) (Val #bkl)) (Val #wl)) (Val #c))
    {{ (s : Loc), RET #s; s ↦ bootstrappedStorage.mk bkl wl }}

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
/-- **The walk's plain callees** (a subset of `bootRestartG.callees`: the WAL's and the backend's calls are
`RestartHyps`'). -/
structure walkR.callees : Prop where
  hWith : ∀ cfg (Q : IProp GF), runProbe cfg Q → clusterWithRun cfg Q
  hClus : ∀ cfg (Q : IProp GF), clusterWithRun cfg Q → clusterRun cfg Q
  hStor : walkR.storage (GF := GF) (hG := hG)
  hFin : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG)
  hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG)
  hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG)
  hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG)
  hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG)
  hRaft : bootstrapRaft.spec (GF := GF) (hG := hG)
  hRows : bootClusterRowsR.spec (GF := GF) (hG := hG)
  hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG)
  hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG)
  hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG)
  hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG)
  hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG)
  hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG)
  hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)
  hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)
  hUint : zap.Uint.spec (GF := GF) (hG := hG)
  hUint64 : zap.Uint64.spec (GF := GF) (hG := hG)
  hStr : zap.String.spec (GF := GF) (hG := hG)
  hInt : zap.Int'.spec (GF := GF) (hG := hG)
  hErr : zap.Error.spec (GF := GF) (hG := hG)
  hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)
  hIDStrP : types.ID.String.spec (GF := GF) (hG := hG)
  hGCh : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG)
  hGTh : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG)
  hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG)
  hBCSSlot : bcsSlotCallees (GF := GF) (hG := hG)

/-- `walkR.callees` with predicates of the errors: `E` of those the walk wraps, `Er` of those it returns (p2-su-err), and the
premise `T` of the peer `TLSInfo` of `NewRoundTripper`'s error (p2-mainlibs, 2026-12-28). -/
structure walkR.calleesErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (E Er : GoInterface → IProp GF) : Prop where
  hWith : ∀ cfg (Q : IProp GF), runProbeErr E cfg Q → clusterWithRunErr Er cfg Q
  hClus : ∀ cfg (Q : IProp GF), clusterWithRunErr Er cfg Q → clusterRunErr Er cfg Q
  hStor : walkR.storage (GF := GF) (hG := hG)
  hFin : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG)
  hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG)
  hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG)
  hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG)
  hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG)
  hRaft : bootstrapRaft.spec (GF := GF) (hG := hG)
  hRows : bootClusterRowsR.spec (GF := GF) (hG := hG)
  hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG)
  hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG)
  hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG)
  hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG)
  hNRT : rafthttp.NewRoundTripper.specErrT T Er (GF := GF) (hG := hG)
  hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG)
  hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)
  hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)
  hUint : zap.Uint.spec (GF := GF) (hG := hG)
  hUint64 : zap.Uint64.spec (GF := GF) (hG := hG)
  hStr : zap.String.spec (GF := GF) (hG := hG)
  hInt : zap.Int'.spec (GF := GF) (hG := hG)
  hErr : zap.Error.spec (GF := GF) (hG := hG)
  hWrap : fmt.ErrorfWrap.specErr E Er (GF := GF) (hG := hG)
  hIDStrP : types.ID.String.spec (GF := GF) (hG := hG)
  hGCh : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG)
  hGTh : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG)
  hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG)
  hBCSSlot : bcsSlotCallees (GF := GF) (hG := hG)

theorem walkR.callees.toErr (h : walkR.callees (GF := GF) (hG := hG)) :
    walkR.calleesErr (fun _ => True) fmtErrorOk errNe (GF := GF) (hG := hG) where
  hWith := h.hWith
  hClus := h.hClus
  hStor := h.hStor
  hFin := h.hFin
  hBCS := h.hBCS
  hGI := h.hGI
  hGT := h.hGT
  hCSS := h.hCSS
  hRaft := h.hRaft
  hRows := h.hRows
  hClose := h.hClose
  hMemberDir := h.hMemberDir
  hWALDir := h.hWALDir
  hPDT := h.hPDT
  hNRT := fun tls dt htls _ => h.hNRT tls dt htls
  hBytes := h.hBytes
  hWarn := h.hWarn
  hInfo := h.hInfo
  hUint := h.hUint
  hUint64 := h.hUint64
  hStr := h.hStr
  hInt := h.hInt
  hErr := h.hErr
  hWrap := fmt.ErrorfWrap.specErr_errNe h.hWrap
  hIDStrP := h.hIDStrP
  hGCh := h.hGCh
  hGTh := h.hGTh
  hSRT := h.hSRT
  hBCSSlot := h.hBCSSlot


/-- **`bootstrap(cfg)` at a restart over the restart walk's hypotheses** (I-W, I-B, I-R, I-S, I-CU; pieces 2-4; the
port of `bootstrap.wp_restartKeptG` onto `RestartHyps`, see the file header). Premises: the walk's plain callees
`hC`; `RestartHyps`' calls (`H`) with C12 at its catch-up fact (`hCU`, polymorphic in `BR`/`MR`, discharged here via
W68's `mrReadTx_realAt`, `bcsBuild_realAt`, and `borrowBR_realAt`); the stopped
incarnation's names pinned (`hPin`, which `imgRestart.law` supplies); the deployment's and configuration's pure
facts (`specRestartBranchAt`'s raft names, `bootCfgOk`, no forced new cluster, fsync on, the dedicated WAL directory,
the read pool's bound). The boot log's commit, `bootLen ≤ σ.commit`, is the WAL read's (`walR.rows.law`, ledger
`cd060c2ad5`); the backend's index may be below it (a backend committed inside the bootstrap batch, F12's `bootPfx`).

Pre: `bootContractRC`'s, with the seam's `Pb` the code's WAL and data handles and `sdAt`, and the memory storages' cells. Post on success: `bootContractRC`'s witnesses and facts, with
`imageRestAtOn` in place of `imageRestAt` and `confAt ∗ confRowW` in place of the pure `confStateIs` (kveq's settled
D1 text: see the report), no relation to the stopped image `(A₀, D₀)` (D1 states none), `bootOkRK` at the backend's
inode and the open WAL, the handed-off WAL `WOh`, the data store's rows `DM.Qd`, and the leftovers. -/
theorem bootstrap.wp_restartWalk [inj : go.BasicIntoValInj]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions] (hC : walkR.callees (GF := GF) (hG := hG))
    (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (rd : Bool) (H : RestartHyps R W DM WOc CU cfg γ id rd)
    (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
      Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ)
    (ρo : ReqNames) (N : Nat) (dir : w64 → List GoString) (ps : List w64) (γw γd γf : GName)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (hPin : RestartTmp.kvPin γ ρo.rd.kv)
    -- the raft names (`specRestartBranchAt`'s)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    -- the configuration
    (Hcok : bootCfgOk cfg) (Hfnc : cfg.ForceNewCluster' = false) (Hns : cfg.UnsafeNoFsync' = false)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (Hlen : cfg.DataDir'.length < 2 ^ 60)
    (Hbnd : threadBound GF ≤ backend.rdPoolN)
    -- (W06 C2) the backend's write-buffer budget at `N`, for D1
    (HN : N + 7 + bootWB ≤ backend.wbInit)
    :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        R.CodeW hG.goose_localGS γw γf ∗ R.CodeD hG.goose_localGS γd γf ∗ W.sdAt γw γd γf ∗
        memberReceipt R hG.goose_localGS γw γd ∗
        threadTok ∗ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ memStorCells (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗
        Lk.B ∗ □ (∀ γB : backend.BNames, Ir γB) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗
        □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (γB : backend.BNames) (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64)
            (A : List EntryModel) (D : backend.Data) (mb : Membership) (u : Bool),
            ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ γ.cl.bootLen ≤ σ.commit ∧
              uint.nat i = A.length ∧ imageRestAtOn ρo.rd.kv γ.boot i A A D ∧
              imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
              (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
              (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
                go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk D)⌝ ∗
            srvRLogLb ⟨γ, [], W64 0⟩ A ∗
            mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
            (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
            confAt γ.cl (uint.nat i) mb ∗ confRowW γ.cl i D mb ∗
            bootOkRK cfg γ id N dir σ Hs i A D ∅ b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) (γo := some γB)
              (rd := rd) ∗
            ⌜i = metaIdx D⌝ ∗ (∃ w : Loc, W.WOh γw w h σ Hs i) ∗ DM.Qd γd γf γB i0 D ∗ memStorCells (∅ : GMap Loc MemStorNamesRec)) }} := by
  have Hk0 : ρo.rd.kv.c0 = W64 0 := hPin.1
  haveI : Persistent (W.sdAt γw γd γf) := W.sdAt_persistent γw γd γf
  haveI : Persistent (memberReceipt R hG.goose_localGS γw γd) := by
    unfold memberReceipt memberInvU snapAvailR; infer_instance
  wp_start as ⟨Hcw, Hcd, #Hsd0, #Hrcpt, Htok, #Hzlg, Hfg, Hvoff, #Hro, Hrauth, HMc, #Htp, HLB, #HIr, #Hsrl, #Hkv⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iassumption
  ihave %Hlgnn := zapLoggerOk_ne_null cfg.Logger' $$ Hzlg
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  wp_auto_lc 7
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_join (iprop(True) : IProp GF) with [] as -
  · ihave #Hhpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
    · iPkgInit
    ihave Hsi : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%rs, #Hrs⟩, -⟩
    wp_apply hC.hUint as %f0 -
    wp_apply hC.hBytes as %hs -
    wp_apply hC.hStr as %f1 -
    wp_apply hC.hInt as %f2 -
    wp_apply hC.hStr as %f3 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hC.hWarn
    · iexact Hzlg
    wp_join_done
    itrivial
  · itrivial
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  -- (2) `TouchDirAll(cfg.DataDir)`
  obtain ⟨M, S, hTouch, hSnap, hBoot⟩ := H.dDirs
  have hT0 := hTouch γd γf .data
  simp only [DataDirSel.path, DataDirSel.ready] at hT0
  wp_apply hT0 $$ [Hcd] as %terr Ht
  · iframe Hcd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hcd⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access data directory: %w" : GoString) =
      go!"cannot access data directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access data directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- (3) `TouchDirAll(cfg.MemberDir())`
  wp_apply (hC.hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  have hT1 := hTouch γd γf .member
  simp only [DataDirSel.path, DataDirSel.ready] at hT1
  wp_apply hT1 $$ [Hcd] as %terr Ht
  · iframe Hcd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hcd⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access member directory: %w" : GoString) =
      go!"cannot access member directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access member directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- (4) `bootstrapSnapshot(cfg)`, its restart arm
  wp_apply (hSnap γd γf) $$ [Hcd] as %ss ⟨#Hss, Hcd⟩
  · iframe Hcd; try iframe #
  -- (5) `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hC.hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hC.hNRT _ _ Hcok.2.2.2.2.2.1) as %prt %perr Hprt
  icases Hprt with (%Hne | ⟨%Heq, #HprtOk⟩)
  · obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- (6) `wal.Exist(cfg.WALDir())`: `true`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  wp_apply (H.wExist γw γf) $$ [Hcw] as %hb ⟨%Hhb, Hcw⟩
  · iframe Hcw
  subst Hhb
  wp_auto
  -- (8) `wal.Unsaved(cfg.Logger, cfg.WALDir())`: not `true`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
  · iframe DedicatedWALDirF
  wp_apply (H.wUnsaved γw γf) $$ [Hcw] as %ub %uerr ⟨%Hub, Hcw⟩
  · iframe Hcw; try iframe #
  try wp_auto
  wp_join at next with [unsaved uerr]
  · cases uerr with
    | nil =>
      have Hubf : ub = false := by
        cases ub
        · rfl
        · exact absurd ⟨rfl, rfl⟩ Hub
      subst Hubf
      wp_auto
      wp_join_done
    | ok ue =>
      wp_auto
      wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
      · iframe DedicatedWALDirF
      wp_apply hC.hStr as %f1 -
      wp_apply hC.hErr as %f2 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hC.hWarn
      · iexact Hzlg
      wp_join_done
  -- (12) `bootstrapBackend(cfg, true)`: D1
  ihave Hlc12 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc1 $Hlc2]
  ihave Hlc34 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc3 $Hlc4]
  ihave Hlc56 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc5 $Hlc6]
  ihave Hlc14 := (lc_split (n := 2) (m := 2)).2 $$ [$Hlc12 $Hlc34]
  ihave Hlc16 := (lc_split (n := 4) (m := 2)).2 $$ [$Hlc14 $Hlc56]
  ihave HlcBoot := (lc_split (n := 6) (m := 1)).2 $$ [$Hlc16 $Hlc7]
  wp_apply (hBoot ρo N γw γd γf Lk Ir HN) $$ [Hfg Hvoff HlcBoot Hcd Hcw Hsd0 HLB] as %bkl %berr Hb
  · iframe Hfg Hvoff HlcBoot Hcd Hcw Hsd0 HLB; iframe #
    ipureintro; exact ⟨Hcok, hPin⟩
  icases Hb with (%Hne | Hb)
  · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
      cases berr with
      | nil => exact absurd rfl Hne
      | ok bi => exact ⟨bi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  icases Hb with ⟨%Heq, Hcw, %bk, %γA, %cil, %d, %Dn, %i0, %r, %so, %A, %u, Hbk, %Hbk0, Hsnap, %Hshape, Hrec, %HsoLe, Hwbt,
    Hrows, Hnew, #Hdb, #Hprov, HSD, HMR, %Himg, #HLb, #Hmv, #Hpair, Hconf, HQd⟩
  subst Heq
  obtain ⟨HbeT, HbD, Hm0eq⟩ := Hbk0
  obtain ⟨HiA, HI, HstOk, Hclaim, Hst, Hvot, Hcvl, Hcvi, Hrm⟩ := Himg
  wp_auto
  -- (14) `fileutil.IsDirWriteable(cfg.WALDir())`: no error
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD4
  · iframe DedicatedWALDirF
  wp_apply (H.wDirW γw γf) $$ [Hcw] as %werr ⟨%Hwe, Hcw⟩
  · iframe Hcw; try iframe #
  subst Hwe
  wp_auto
  -- (16) `bootstrapWALFromSnapshot(cfg, backend)`
  wp_apply hC.hInfo
  · iexact Hzlg
  wp_apply (walFromSnapR_wp R W WOc CR CU cfg id γ H.wOpen H.wToC hCU H.wRows hC.hBCSSlot hC.hInfo hC.hIDStrP hC.hStr
      hC.hUint64 hC.hGCh hC.hGTh hC.hSRT Hfnc Hns N bkl bk so γw γd γf r γA cil d Dn i0
      (iprop(∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) Lk Ir HbD Hm0eq
      (walkR.on_membersDecode d HI) Hshape HsoLe)
    $$ [Hbk Hsnap Hrec Hcw Hrows Hnew HMR HSD]
    as %bwl ⟨%v, %h, %σ, %Hs, %cid, Hbw, %Hv, Hbk, Hrows, Hnew, HrOk, Harea, HRR, %Hσ, HWOh, -⟩
  · iframe Hbk Hsnap Hrec Hcw Hrows Hnew HMR HSD Hsrl; iframe #
  ihave Hnew := bootBackendNewIn_to_M γ.cl N γA d Dn (some i0) Ir $$ Hnew
  obtain ⟨Hvlg, Hvhw⟩ := Hv
  obtain ⟨Hrf, Hb0, Hbi, Hic, Hit, HbLc⟩ := Hσ
  icases bootBackendRowsRAtX_pure cfg bk γA cil d γ.cl σ.hs.Term' _ Lk $$ Hrows with ⟨Hrows, %Hbe⟩
  obtain ⟨Hbe1, HbeM, HbeR, HbeC⟩ := Hbe
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iunfold walRecRows at HRR
  icases HRR with ⟨⟨%co, Hsnap⟩, #Hmeta, #Hhs, #Hez⟩
  try wp_auto
  -- (18) `bootstrapCluster(cfg, bwal, prt)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hProbe : runProbe cfg (DM.Qd γd γf d.γB i0 Dn) := by
    iintro %Φ Hpre Hpost
    iapply (H.dProbe γd γf d.γB i0 Dn) $$ Hpre
    inext
    iintro %e ⟨He, Hq⟩
    iapply Hpost
    iframe He
    iright; iexact Hq
  have hClusT := hC.hClus cfg _ (hC.hWith cfg _ hProbe) bwl prt (DFrac.own 1) v DFrac.discard
    (snapshotMetadata.mk id cid) Hbwnn Hvhw
  wp_apply hClusT $$ [HQd Hbw] as %c %cerr ⟨Hbw, -, Hc⟩
  · iframe HQd Hbw Hmeta; try iframe #
    ipureintro; exact ⟨Hlen, Hwne⟩
  icases Hc with (%Hne | ⟨%Heq, HQd, %bc, Hc, %Hbc, Hcb⟩)
  · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    iunfold bootBackendNewM at Hnew
    icases Hnew with ⟨Hnew, -⟩
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HB, #HSC, Hleft, -⟩
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HB
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)))
      (fun _ => iprop(True)) d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  obtain ⟨Hbcid, Hbcrm⟩ := Hbc
  wp_auto
  -- (19) `bootstrapStorage(cfg, backend, bwal, cluster)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hStorT := hC.hStor cfg bkl bwl c Hbwnn
  wp_apply hStorT as %sl Hs
  · iframe #
  -- (20) `cluster.Finalize(cfg, s)`, its restart arm
  have Himgok : membership.clusterImageOk (schema.withMemBkts (backend.rbData d.P Dn))
      (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem :=
    walkR.on_clusterImageOk_mem d.P HI (schema.kb_RB d _ (by decide)) (schema.kb_RB d _ (by decide))
      (schema.kb_RB d _ (by decide)) (ms := (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem)
      (by rw [Hk0]; exact Hcvi)
  have Hfo := restMemAt_finalizeOk ps γ.boot A id (min (uint.nat (metaIdx Dn)) γ.boot.length) Hst Hlog Hpsnd Hidps
  iunfold bootBackendNewM at Hnew
  icases Hnew with ⟨Hnew, Hck⟩
  have hFinT := hC.hFin cfg U c sl bc (bootstrappedStorage.mk bkl bwl) bk v d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N Dn (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
      (DFrac.own 1) id cid (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem
      (membership.memUrls (memBoot γ.boot)) (some i0)
      (fun h => by rw [Hvhw] at h; cases h) (fun _ => ⟨HbeT, Himgok, Hfo.1, Hfo.2.1, Hfo.2.2, Hvot⟩)
      Hbe1 HbeM HbeR HbeC
  simp only [Hvhw, ↓reduceIte] at hFinT
  wp_apply hFinT $$ [Hc Hs Hbk Hbw Hnew Hwbt Hcb] as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, #HnNC, Hfin⟩
  · iframe Hc Hs Hbk Hbw Hnew Hwbt Hcb; try iframe #
  rw [walkR.on_withMemBkts HI] at *
  icases Hfin with (%Hne | ⟨%Heq, Hdone⟩)
  · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    iunfold bootNewPostIn at Hnew
    icases Hnew with ⟨#HB, #HSC, Hleft, -⟩
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HB
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)))
      (fun _ => iprop(True)) d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  -- (2026-12-22) the version field's tie at the rest model's buckets, as the image's
  ihave Hdone := bootClusterDoneR_bk (bk' := (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).bk) (fun hv => by
    have h := walkR.on_clusterVerIn d.P HI (schema.kb_RB d _ (by decide)) (min (uint.nat (metaIdx Dn)) γ.boot.length) hv
    rw [Hk0] at h; exact h) $$ Hdone
  try wp_auto
  -- (22-25) the snapshot's conf state from the backend's members
  icases snapCC_meta_open v.snapshot' _ $$ Hsnap with ⟨%pm, %Hsnn, Hsmeta, Hsm, Hsclose⟩
  rw [show decide (v.snapshot' = null) = false from decide_eq_false Hsnn]
  try wp_auto
  rw [Hbe1]
  wp_apply (bootRestartG.confState_wp hC.hBCS Hbnd cfg.Logger' d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N Dn (some i0)
      (walkR.on_membersDecode d HI) HbeM HbeR)
    $$ [Htok Hnew] as %csv ⟨Htok, Hnew, %keys, ⟨%Hkeys, %Hknd, %Hcsv⟩, Hvs, Hls⟩
  · iframe Htok Hnew; try iframe #
    ipureintro; exact Hlgnn
  icases smCC_setCS pm _ $$ Hsm with ⟨%pc, %Hpmnn, Hpc, Hset⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hslnn⟩
  iStructNamedSuffix Hbw "W"
  iStructNamedSuffix Hs "S"
  wp_auto
  ihave Hcs0 := csOwn_of_struct cs_ptr csv.Voters' csv.Learners' _ _ ⊤ $$ [cs Hvs Hls]
  · isplitl [cs]
    · rw [← Hcsv]; iexact cs
    iframe Hvs Hls
  imod Hcs0
  icases csOptCC_of_ownCSM cs_ptr _ $$ Hcs0 with ⟨%cc, Hcc, %Hccm⟩
  ihave Hsm := Hset $$ %cs_ptr %(some cc) Hpc Hcc
  wp_apply (hC.hGI pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; simp only [smOptCC]; iexact Hsm
  wp_apply hC.hUint64 as %f0 -
  wp_apply (hC.hGT pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; iexact Hsm
  wp_apply hC.hUint64 as %f1 -
  ihave Hsm : smPtsCC pm (DFrac.own 1) (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) $$ [Hsm]
  · simp only [smOptCC]; iexact Hsm
  iunfold smPtsCC at Hsm
  icases Hsm with ⟨%pc', %pi, %pt, %-, Hpc, Hcc, Hpi, Hoi, Hpt, Hot, Hpb⟩
  wp_auto
  wp_apply (hC.hCSS pc' (DFrac.own 1) (some cc)) $$ [Hcc] as %str Hcc
  · iframe #; iexact Hcc
  wp_apply hC.hStr as %f2 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hC.hInfo
  · iexact Hzlg
  ihave Hsm : smPtsCC pm (DFrac.own 1) ⟨some cc, some σ.base.index', some σ.base.term', []⟩
    $$ [Hpc Hcc Hpi Hoi Hpt Hot Hpb]
  · iunfold smPtsCC
    iexists pc', pi, pt
    isplitr
    · ipureintro; exact Hpmnn
    iframe
  ihave Hsnap := Hsclose $$ %(SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) Hsmeta Hsm
  ihave Hsa := snapArg_of_cc v.snapshot' cc σ Hccm.2 $$ Hsnap
  ihave Hbw : (bwl ↦ v : IProp GF) $$ [lgW haveWALW wW stW entsW meta'W snapshotW]
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hs : (sl ↦ bootstrappedStorage.mk bkl bwl : IProp GF) $$ [backendS walS]
  · iapply typedPointsto_combine _ _ _ Hslnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  try wp_auto
  -- (26) `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hRaftT := hC.hRaft cfg U c bwl bc v (DFrac.own 1) (DFrac.own 1) DFrac.discard (snapshotMetadata.mk id cid) σ
    cc.model (DFrac.own 1) DFrac.discard (fun h => by rw [Hvhw] at h; cases h)
  simp only [Hvhw, ↓reduceIte] at hRaftT
  iapply wp_fupd
  wp_apply hRaftT $$ [Hbw Hsa] as %rl ⟨Hbw, %bv, Hr, Hraft, -, -, -⟩
  · iframe Hbw Hmeta Hsa Hhs Hez; try iframe #
    isplitr
    · ipureintro
      refine ⟨Hcok.2.2.2.2.1, fun h => Hps0 (h ▸ Hidps), ?_, ?_⟩
      · rw [Hid]; exact HidOk.1
      · rw [Hid]; exact HidOk.2
    ipureintro
    refine ⟨Hrf.1, by have := Hrf.2.1; omega, Hb0⟩
  have hpe : ps = bootGo.ps U cfg.InitialClusterToken' := Hvs.symm.trans Hvsb
  have hsort := restMemAt_idsSorted γ.boot A ps (min (uint.nat (metaIdx Dn)) γ.boot.length) Hst Hlog Hpsnd (by
      rw [hpe]; exact bootGo.ps_lt U _ (by rw [← hpe]; exact Hpsnd))
  have hcs : v3ConfStateIs Dn cc.model := by
    rw [Hccm.1]
    exact v3ConfStateIs_of_keys Dn (backend.rbData d.P Dn) (walkR.on_membersDecode d HI)
      (rbData_members d Dn) keys Hkeys Hknd
  icases bootRaftBuiltR_fresh ∅ _ _ _ _ _ $$ HMc Hraft with ⟨%hM, HMc, Hraft⟩
  ihave Hrows : bootBackendRowsRAtX cfg bk γA cil d γ.cl σ.hs.Term' (bootPathRow cfg d.γB.db (some i0)) Lk rd
    $$ [Hrows]
  · simp only [bootPathRow]; iexact Hrows
  ihave Hok := bootRestartG.okRK hC.hRows cfg γ id N dir σ Hs (metaIdx Dn) A Dn ∅ _ _
    (bootstrappedStorage.mk bkl bwl) bk v bc bv γA cil d cid cc.model ps h i0
    hM ⟨Hpsne, Hpsnd, Hps0, Hidps, Hvs, Hlog⟩ hsort (restMemAt_dir γ.boot A ps _ dir Hst Hlog Hpsnd Hdir)
    (memBootUrls_dir ps γ.boot dir Hlog Hdir) rfl Hbcid Hbcrm
    hcs HbD Hm0eq Lk Ir (rd := rd) (some d.γB) (fun _ h => Option.some.inj h) $$ [«$r0» Hs Hbk Hbw Hc Hr HrOk Harea Hraft Hrauth Hdone Hrows Hnew Hck]
  · iframe «$r0» Hs Hbk Hbw Hc Hr HrOk Harea Hraft Hrauth Hdone Hrows Hnew Hck; iframe Hss HprtOk
    ipureintro; exact Hlen
  imod Hok
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; rfl
  icases Hconf with ⟨%mb, Hca, Hrw⟩
  iexists d.γB, i0, h, σ, Hs, metaIdx Dn, A, Dn, mb, u
  iframe Hok HLb Hmv Hpair Hca Hrw HQd HMc
  isplitr
  · ipureintro
    exact ⟨Hbi, Hic, HbLc, HiA, HI, HstOk, Hrm, Hclaim⟩
  isplitr
  · ipureintro; rfl
  iexists v.w'; iexact HWOh

/-- **`bootstrap(cfg)` at a restart over split-share `applyThreadQ … q`, installed `Pr`, link cert `LkP`,
and hook-cert law `HkAt`**. The receipt and the hook law share the outer apply names.
The inner names in bootOkRK are the same at construction, so the member can record
that equality. The generic adapter ignores the outer names. (Uses
`Finalize.specPr`, `bootRestartG.confState_wp`, and `bootRestartG.okRKQ`, preserving `bootstrap.wp_restartWalk`
untouched). -/
theorem bootstrap.wp_restartWalkQ [inj : go.BasicIntoValInj]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions] (hC : walkR.callees (GF := GF) (hG := hG))
    (hFinPr : bootstrappedCluster.Finalize.specPr (GF := GF) (hG := hG))
    (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (rd : Bool) (q : Qp)
    (Pr : ReqNames → ApplyNames → GMap GoString backend.BktData → IProp GF)
    (LkP : ReqNames → TLink GF → IProp GF)
    (QdAt : ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF)
    (HkOk : ReqNames → ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop)
    (HkAt : ReqNames → ApplyNames → ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop)
    (hAt : ∀ ρ γA P Hk, HkOk ρ γA P Hk → HkAt ρ γA γA P Hk)
    (hRbUpd : ∀ (ρo : ReqNames) (γA : ApplyNames) (r : GMap GoString backend.BktData),
      ⊢ backend.rbUpdS (GF := GF) (Pr ρo γA) (fun _ => True) r (schema.withMemBkts r))
    (H : RestartHypsPrQ R W DM WOc CU cfg γ id rd q Pr LkP HkOk QdAt)
    (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
      Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ)
    (ρo : ReqNames) (N : Nat) (dir : w64 → List GoString) (ps : List w64) (γw γd γf : GName)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (hPin : RestartTmp.kvPin γ ρo.rd.kv)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    (Hcok : bootCfgOk cfg) (Hfnc : cfg.ForceNewCluster' = false) (Hns : cfg.UnsafeNoFsync' = false)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (Hlen : cfg.DataDir'.length < 2 ^ 60)
    (Hbnd : threadBound GF ≤ backend.rdPoolN)
    (HN : N + 7 + bootWB ≤ backend.wbInit) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        R.CodeW hG.goose_localGS γw γf ∗ R.CodeD hG.goose_localGS γd γf ∗ W.sdAt γw γd γf ∗
        memberReceipt R hG.goose_localGS γw γd ∗
        threadTok ∗ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ memStorCells (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗
        Lk.B ∗ □ LkP ρo Lk ∗ □ (∀ γB : backend.BNames, Ir γB) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗
        □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (γB : backend.BNames) (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64)
            (A : List EntryModel) (D : backend.Data) (mb : Membership) (u : Bool)
            (Hk : backend.Data → IProp GF) (γA : ApplyNames),
            ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ γ.cl.bootLen ≤ σ.commit ∧
              uint.nat i = A.length ∧ imageRestAtOn ρo.rd.kv γ.boot i A A D ∧
              imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
              (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
              (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
                go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk D)⌝ ∗
            srvRLogLb ⟨γ, [], W64 0⟩ A ∗
            mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
            (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
            confAt γ.cl (uint.nat i) mb ∗ confRowW γ.cl i D mb ∗
            bootOkRK cfg γ id N dir σ Hs i A D ∅ b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) (γo := some γB)
              (rd := rd) (Pr := Pr ρo) (Hk := Hk) (HkOk := HkAt ρo γA) (qo := some q) ∗
            ⌜i = metaIdx D⌝ ∗ (∃ w : Loc, W.WOh γw w h σ Hs i) ∗ QdAt γA γd γf γB i0 D ∗ memStorCells (∅ : GMap Loc MemStorNamesRec)) }} := by
  have Hk0 : ρo.rd.kv.c0 = W64 0 := hPin.1
  haveI : Persistent (W.sdAt γw γd γf) := W.sdAt_persistent γw γd γf
  haveI : Persistent (memberReceipt R hG.goose_localGS γw γd) := by
    unfold memberReceipt memberInvU snapAvailR; infer_instance
  wp_start as ⟨Hcw, Hcd, #Hsd0, #Hrcpt, Htok, #Hzlg, Hfg, Hvoff, #Hro, Hrauth, HMc, #Htp, HLB, #HLkP, #HIr, #Hsrl, #Hkv⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iassumption
  ihave %Hlgnn := zapLoggerOk_ne_null cfg.Logger' $$ Hzlg
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  wp_auto_lc 8
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_join (iprop(True) : IProp GF) with [] as -
  · ihave #Hhpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
    · iPkgInit
    ihave Hsi : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%rs, #Hrs⟩, -⟩
    wp_apply hC.hUint as %f0 -
    wp_apply hC.hBytes as %hs -
    wp_apply hC.hStr as %f1 -
    wp_apply hC.hInt as %f2 -
    wp_apply hC.hStr as %f3 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hC.hWarn
    · iexact Hzlg
    wp_join_done
    itrivial
  · itrivial
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  -- (2) `TouchDirAll(cfg.DataDir)`
  obtain ⟨M, S, hTouch, hSnap, hBoot⟩ := H.dDirs
  have hT0 := hTouch γd γf .data
  simp only [DataDirSel.path, DataDirSel.ready] at hT0
  wp_apply hT0 $$ [Hcd] as %terr Ht
  · iframe Hcd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hcd⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access data directory: %w" : GoString) =
      go!"cannot access data directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access data directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- (3) `TouchDirAll(cfg.MemberDir())`
  wp_apply (hC.hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  have hT1 := hTouch γd γf .member
  simp only [DataDirSel.path, DataDirSel.ready] at hT1
  wp_apply hT1 $$ [Hcd] as %terr Ht
  · iframe Hcd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hcd⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access member directory: %w" : GoString) =
      go!"cannot access member directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access member directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- (4) `bootstrapSnapshot(cfg)`
  wp_apply (hSnap γd γf) $$ [Hcd] as %ss ⟨#Hss, Hcd⟩
  · iframe Hcd; try iframe #
  -- (5) `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hC.hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hC.hNRT _ _ Hcok.2.2.2.2.2.1) as %prt %perr Hprt
  icases Hprt with (%Hne | ⟨%Heq, #HprtOk⟩)
  · obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- (6) `wal.Exist(cfg.WALDir())`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  wp_apply (H.wExist γw γf) $$ [Hcw] as %hb ⟨%Hhb, Hcw⟩
  · iframe Hcw
  subst Hhb
  wp_auto
  -- (8) `wal.Unsaved(cfg.Logger, cfg.WALDir())`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
  · iframe DedicatedWALDirF
  wp_apply (H.wUnsaved γw γf) $$ [Hcw] as %ub %uerr ⟨%Hub, Hcw⟩
  · iframe Hcw; try iframe #
  try wp_auto
  wp_join at next with [unsaved uerr]
  · cases uerr with
    | nil =>
      have Hubf : ub = false := by
        cases ub
        · rfl
        · exact absurd ⟨rfl, rfl⟩ Hub
      subst Hubf
      wp_auto
      wp_join_done
    | ok ue =>
      wp_auto
      wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
      · iframe DedicatedWALDirF
      wp_apply hC.hStr as %f1 -
      wp_apply hC.hErr as %f2 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hC.hWarn
      · iexact Hzlg
      wp_join_done
  -- (12) `bootstrapBackend(cfg, true)`: D1 at `(Pr, LkP, HkOk, q)`
  ihave Hlc12 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc1 $Hlc2]
  ihave Hlc34 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc3 $Hlc4]
  ihave Hlc56 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc5 $Hlc6]
  ihave Hlc78 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc7 $Hlc8]
  ihave Hlc14 := (lc_split (n := 2) (m := 2)).2 $$ [$Hlc12 $Hlc34]
  ihave Hlc58 := (lc_split (n := 2) (m := 2)).2 $$ [$Hlc56 $Hlc78]
  ihave HlcBoot := (lc_split (n := 4) (m := 4)).2 $$ [$Hlc14 $Hlc58]
  wp_apply (hBoot ρo N γw γd γf Lk Ir HN) $$ [Hfg Hvoff HlcBoot Hcd Hcw Hsd0 HLB] as %bkl %berr Hb
  · iframe Hfg Hvoff HlcBoot Hcd Hcw Hsd0 HLB; iframe #
    ipureintro; exact ⟨Hcok, hPin⟩
  icases Hb with (%Hne | Hb)
  · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
      cases berr with
      | nil => exact absurd rfl Hne
      | ok bi => exact ⟨bi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  icases Hb with ⟨%Heq, Hcw, %bk, %γA, %cil, %d, %Dn, %i0, %r, %so, %A, %u, %Hk, Hbk, %Hbk0, Hsnap, %Hshape, Hrec, %HsoLe, Hwbt,
    Hrows, Hnew, %hHkOk, #Hdb, #Hprov, HSD, HMR, %Himg, #HLb, #Hmv, #Hpair, Hconf, HQd⟩
  subst Heq
  obtain ⟨HbeT, HbD, Hm0eq⟩ := Hbk0
  obtain ⟨HiA, HI, HstOk, Hclaim, Hst, Hvot, Hcvl, Hcvi, Hrm⟩ := Himg
  wp_auto
  -- (14) `fileutil.IsDirWriteable(cfg.WALDir())`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD4
  · iframe DedicatedWALDirF
  wp_apply (H.wDirW γw γf) $$ [Hcw] as %werr ⟨%Hwe, Hcw⟩
  · iframe Hcw; try iframe #
  subst Hwe
  wp_auto
  -- (16) `bootstrapWALFromSnapshot(cfg, backend)` at `q` and `(Pr ρo γA, Hk)`
  wp_apply hC.hInfo
  · iexact Hzlg
  wp_apply (walFromSnapR_wpQ R W WOc CR CU cfg id γ H.wOpen H.wToC hCU H.wRows hC.hBCSSlot hC.hInfo hC.hIDStrP hC.hStr
      hC.hUint64 hC.hGCh hC.hGTh hC.hSRT Hfnc Hns N bkl bk so γw γd γf r γA q cil d Dn i0
      (iprop(∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) Lk Ir HbD Hm0eq
      (walkR.on_membersDecode d HI) Hshape HsoLe (Pr ρo γA) Hk)
    $$ [Hbk Hsnap Hrec Hcw Hrows Hnew HMR HSD]
    as %bwl ⟨%v, %h, %σ, %Hs, %cid, Hbw, %Hv, Hbk, Hrows, Hnew, HrOk, Harea, HRR, %Hσ, HWOh, -⟩
  · iframe Hbk Hsnap Hrec Hcw Hrows Hnew HMR HSD Hsrl; iframe #
  ihave Hnew := bootBackendNewIn_to_M γ.cl N γA d Dn (some i0) Ir (Pr := Pr ρo γA) (Hk := Hk) $$ Hnew
  obtain ⟨Hvlg, Hvhw⟩ := Hv
  obtain ⟨Hrf, Hb0, Hbi, Hic, Hit, HbLc⟩ := Hσ
  icases bootBackendRowsRAtXQ_pure cfg bk γA q cil d γ.cl σ.hs.Term' _ Lk $$ Hrows with ⟨Hrows, %Hbe⟩
  obtain ⟨Hbe1, HbeM, HbeR, HbeC⟩ := Hbe
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iunfold walRecRows at HRR
  icases HRR with ⟨⟨%co, Hsnap⟩, #Hmeta, #Hhs, #Hez⟩
  try wp_auto
  -- (18) `bootstrapCluster(cfg, bwal, prt)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hProbe : runProbe cfg (QdAt γA γd γf d.γB i0 Dn) := by
    iintro %Φ Hpre Hpost
    iapply (H.dProbe γA γd γf d.γB i0 Dn) $$ Hpre
    inext
    iintro %e ⟨He, Hq⟩
    iapply Hpost
    iframe He
    iright; iexact Hq
  have hClusT := hC.hClus cfg _ (hC.hWith cfg _ hProbe) bwl prt (DFrac.own 1) v DFrac.discard
    (snapshotMetadata.mk id cid) Hbwnn Hvhw
  wp_apply hClusT $$ [HQd Hbw] as %c %cerr ⟨Hbw, -, Hc⟩
  · iframe HQd Hbw Hmeta; try iframe #
    ipureintro; exact ⟨Hlen, Hwne⟩
  icases Hc with (%Hne | ⟨%Heq, HQd, %bc, Hc, %Hbc, Hcb⟩)
  · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    iunfold bootBackendNewM at Hnew
    icases Hnew with ⟨Hnew, -⟩
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HB, #HSC, Hleft, -⟩
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ (Pr ρo γA) $$ HB
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)))
      (Pr ρo γA) d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  obtain ⟨Hbcid, Hbcrm⟩ := Hbc
  wp_auto
  -- (19) `bootstrapStorage(cfg, backend, bwal, cluster)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hStorT := hC.hStor cfg bkl bwl c Hbwnn
  wp_apply hStorT as %sl Hs
  · iframe #
  -- (20) `cluster.Finalize(cfg, s)` at `(Pr ρo γA, Hk)`
  have Himgok : membership.clusterImageOk (schema.withMemBkts (backend.rbData d.P Dn))
      (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem :=
    walkR.on_clusterImageOk_mem d.P HI (schema.kb_RB d _ (by decide)) (schema.kb_RB d _ (by decide))
      (schema.kb_RB d _ (by decide)) (ms := (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem)
      (by rw [Hk0]; exact Hcvi)
  have Hfo := restMemAt_finalizeOk ps γ.boot A id (min (uint.nat (metaIdx Dn)) γ.boot.length) Hst Hlog Hpsnd Hidps
  iunfold bootBackendNewM at Hnew
  icases Hnew with ⟨Hnew, Hck⟩
  have hFinT := hFinPr cfg U c sl bc (bootstrappedStorage.mk bkl bwl) bk v d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N Dn (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
      (DFrac.own 1) id cid (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem
      (membership.memUrls (memBoot γ.boot)) (some i0) (fun _ => Pr ρo γA) (fun _ => Hk)
      (fun h => by rw [Hvhw] at h; cases h) (fun _ => ⟨HbeT, Himgok, Hfo.1, Hfo.2.1, Hfo.2.2, Hvot⟩)
      Hbe1 HbeM HbeR HbeC
  simp only [Hvhw, ↓reduceIte] at hFinT
  wp_apply hFinT $$ [Hc Hs Hbk Hbw Hnew Hwbt Hcb] as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, #HnNC, Hfin⟩
  · iframe Hc Hs Hbk Hbw Hnew Hwbt Hcb; try iframe #
    iapply hRbUpd ρo γA (backend.rbData d.P Dn)
  rw [walkR.on_withMemBkts HI] at *
  icases Hfin with (%Hne | ⟨%Heq, Hdone⟩)
  · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    iunfold bootNewPostIn at Hnew
    icases Hnew with ⟨#HB, #HSC, Hleft, -⟩
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ (Pr ρo γA) $$ HB
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)))
      (Pr ρo γA) d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  -- (2026-12-22) the version field's tie at the rest model's buckets, as the image's
  ihave Hdone := bootClusterDoneR_bk (bk' := (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).bk) (fun hv => by
    have h := walkR.on_clusterVerIn d.P HI (schema.kb_RB d _ (by decide)) (min (uint.nat (metaIdx Dn)) γ.boot.length) hv
    rw [Hk0] at h; exact h) $$ Hdone
  try wp_auto
  -- (22-25) conf state from backend members at `(Pr ρo γA, Hk)`
  icases snapCC_meta_open v.snapshot' _ $$ Hsnap with ⟨%pm, %Hsnn, Hsmeta, Hsm, Hsclose⟩
  rw [show decide (v.snapshot' = null) = false from decide_eq_false Hsnn]
  try wp_auto
  rw [Hbe1]
  wp_apply (bootRestartG.confState_wp hC.hBCS Hbnd cfg.Logger' d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N Dn (some i0)
      (walkR.on_membersDecode d HI) HbeM HbeR (fun _ => Pr ρo γA) (fun _ => Hk))
    $$ [Htok Hnew] as %csv ⟨Htok, Hnew, %keys, ⟨%Hkeys, %Hknd, %Hcsv⟩, Hvs, Hls⟩
  · iframe Htok Hnew; try iframe #
    ipureintro; exact Hlgnn
  icases smCC_setCS pm _ $$ Hsm with ⟨%pc, %Hpmnn, Hpc, Hset⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hslnn⟩
  iStructNamedSuffix Hbw "W"
  iStructNamedSuffix Hs "S"
  wp_auto
  ihave Hcs0 := csOwn_of_struct cs_ptr csv.Voters' csv.Learners' _ _ ⊤ $$ [cs Hvs Hls]
  · isplitl [cs]
    · rw [← Hcsv]; iexact cs
    iframe Hvs Hls
  imod Hcs0
  icases csOptCC_of_ownCSM cs_ptr _ $$ Hcs0 with ⟨%cc, Hcc, %Hccm⟩
  ihave Hsm := Hset $$ %cs_ptr %(some cc) Hpc Hcc
  wp_apply (hC.hGI pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; simp only [smOptCC]; iexact Hsm
  wp_apply hC.hUint64 as %f0 -
  wp_apply (hC.hGT pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; iexact Hsm
  wp_apply hC.hUint64 as %f1 -
  ihave Hsm : smPtsCC pm (DFrac.own 1) (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) $$ [Hsm]
  · simp only [smOptCC]; iexact Hsm
  iunfold smPtsCC at Hsm
  icases Hsm with ⟨%pc', %pi, %pt, %-, Hpc, Hcc, Hpi, Hoi, Hpt, Hot, Hpb⟩
  wp_auto
  wp_apply (hC.hCSS pc' (DFrac.own 1) (some cc)) $$ [Hcc] as %str Hcc
  · iframe #; iexact Hcc
  wp_apply hC.hStr as %f2 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hC.hInfo
  · iexact Hzlg
  ihave Hsm : smPtsCC pm (DFrac.own 1) ⟨some cc, some σ.base.index', some σ.base.term', []⟩
    $$ [Hpc Hcc Hpi Hoi Hpt Hot Hpb]
  · iunfold smPtsCC
    iexists pc', pi, pt
    isplitr
    · ipureintro; exact Hpmnn
    iframe
  ihave Hsnap := Hsclose $$ %(SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) Hsmeta Hsm
  ihave Hsa := snapArg_of_cc v.snapshot' cc σ Hccm.2 $$ Hsnap
  ihave Hbw : (bwl ↦ v : IProp GF) $$ [lgW haveWALW wW stW entsW meta'W snapshotW]
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hs : (sl ↦ bootstrappedStorage.mk bkl bwl : IProp GF) $$ [backendS walS]
  · iapply typedPointsto_combine _ _ _ Hslnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  try wp_auto
  -- (26) `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hRaftT := hC.hRaft cfg U c bwl bc v (DFrac.own 1) (DFrac.own 1) DFrac.discard (snapshotMetadata.mk id cid) σ
    cc.model (DFrac.own 1) DFrac.discard (fun h => by rw [Hvhw] at h; cases h)
  simp only [Hvhw, ↓reduceIte] at hRaftT
  iapply wp_fupd
  wp_apply hRaftT $$ [Hbw Hsa] as %rl ⟨Hbw, %bv, Hr, Hraft, -, -, -⟩
  · iframe Hbw Hmeta Hsa Hhs Hez; try iframe #
    isplitr
    · ipureintro
      refine ⟨Hcok.2.2.2.2.1, fun h => Hps0 (h ▸ Hidps), ?_, ?_⟩
      · rw [Hid]; exact HidOk.1
      · rw [Hid]; exact HidOk.2
    ipureintro
    refine ⟨Hrf.1, by have := Hrf.2.1; omega, Hb0⟩
  have hpe : ps = bootGo.ps U cfg.InitialClusterToken' := Hvs.symm.trans Hvsb
  have hsort := restMemAt_idsSorted γ.boot A ps (min (uint.nat (metaIdx Dn)) γ.boot.length) Hst Hlog Hpsnd (by
      rw [hpe]; exact bootGo.ps_lt U _ (by rw [← hpe]; exact Hpsnd))
  have hcs : v3ConfStateIs Dn cc.model := by
    rw [Hccm.1]
    exact v3ConfStateIs_of_keys Dn (backend.rbData d.P Dn) (walkR.on_membersDecode d HI)
      (rbData_members d Dn) keys Hkeys Hknd
  icases bootRaftBuiltR_fresh ∅ _ _ _ _ _ $$ HMc Hraft with ⟨%hM, HMc, Hraft⟩
  ihave Hrows : bootBackendRowsRAtXQ cfg bk γA q cil d γ.cl σ.hs.Term' (bootPathRow cfg d.γB.db (some i0)) Lk rd
    $$ [Hrows]
  · simp only [bootPathRow]; iexact Hrows
  ihave Hok := bootRestartG.okRKQ hC.hRows cfg γ id N dir σ Hs (metaIdx Dn) A Dn ∅ _ _
    (bootstrappedStorage.mk bkl bwl) bk v bc bv γA cil d cid cc.model ps h i0
    hM ⟨Hpsne, Hpsnd, Hps0, Hidps, Hvs, Hlog⟩ hsort (restMemAt_dir γ.boot A ps _ dir Hst Hlog Hpsnd Hdir)
    (memBootUrls_dir ps γ.boot dir Hlog Hdir) rfl Hbcid Hbcrm
    hcs HbD Hm0eq Lk Ir (rd := rd) (some d.γB) (fun _ h => Option.some.inj h)
    (Pr := Pr ρo) (Hk := Hk) (HkOk := HkAt ρo γA) (hHkOk := hAt _ _ _ _ hHkOk) (q := q)
    $$ [«$r0» Hs Hbk Hbw Hc Hr HrOk Harea Hraft Hrauth Hdone Hrows Hnew Hck]
  · iframe «$r0» Hs Hbk Hbw Hc Hr HrOk Harea Hraft Hrauth Hdone Hrows Hnew Hck; iframe Hss HprtOk
    ipureintro; exact Hlen
  imod Hok
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; rfl
  icases Hconf with ⟨%mb, Hca, Hrw⟩
  iexists d.γB, i0, h, σ, Hs, metaIdx Dn, A, Dn, mb, u, Hk, γA
  iframe Hok HLb Hmv Hpair Hca Hrw HQd HMc
  isplitr
  · ipureintro
    exact ⟨Hbi, Hic, HbLc, HiA, HI, HstOk, Hrm, Hclaim⟩
  isplitr
  · ipureintro; rfl
  iexists v.w'; iexact HWOh

/-- **`bootstrap(cfg)` at saved-CI (`ciSaved gBoot γ.cl`), `bootSeal gBoot i`, and provenance-indexed `TMs`**
(saved-CI selected-owner restart walk: consumes `RestartHypsPrQTM`, runs `walFromSnapR_wpQS`,
`bootBackendNewInQTM_to_M`, `Finalize.specPr`, `bootRestartG.confState_wp`, and `bootRestartG.okRKQS`,
preserving `bootstrap.wp_restartWalk` and `bootstrap.wp_restartWalkQ` untouched). -/
theorem bootstrap.wp_restartWalkQS [inj : go.BasicIntoValInj]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions] (hC : walkR.callees (GF := GF) (hG := hG))
    (hFinPr : bootstrappedCluster.Finalize.specPr (GF := GF) (hG := hG))
    (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (rd : Bool) (q : Qp)
    (TMs : Option Nat → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (Pr : ReqNames → ApplyNames → GMap GoString backend.BktData → IProp GF)
    (LkP : ReqNames → TLink GF → IProp GF)
    (QdAt : ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF)
    (HkOk : ReqNames → ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop)
    (HkAt : ReqNames → ApplyNames → ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop)
    (hAt : ∀ ρ γA P Hk, HkOk ρ γA P Hk → HkAt ρ γA γA P Hk)
    (hRbUpd : ∀ (ρo : ReqNames) (γA : ApplyNames) (r : GMap GoString backend.BktData),
      ⊢ backend.rbUpdS (GF := GF) (Pr ρo γA) (fun _ => True) r (schema.withMemBkts r))
    (H : RestartHypsPrQTM R W DM WOc CU cfg γ id rd q TMs Pr LkP HkOk QdAt)
    (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
      Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ)
    (ρo : ReqNames) (N : Nat) (dir : w64 → List GoString) (ps : List w64) (γw γd γf : GName)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (hPin : RestartTmp.kvPin γ ρo.rd.kv)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    (Hcok : bootCfgOk cfg) (Hfnc : cfg.ForceNewCluster' = false) (Hns : cfg.UnsafeNoFsync' = false)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (Hlen : cfg.DataDir'.length < 2 ^ 60)
    (Hbnd : threadBound GF ≤ backend.rdPoolN)
    (HN : N + 7 + bootWB ≤ backend.wbInit) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        R.CodeW hG.goose_localGS γw γf ∗ R.CodeD hG.goose_localGS γd γf ∗ W.sdAt γw γd γf ∗
        memberReceipt R hG.goose_localGS γw γd ∗
        threadTok ∗ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ memStorCells (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗
        Lk.B ∗ □ LkP ρo Lk ∗ □ (∀ γB : backend.BNames, Ir γB) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗
        □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (γB : backend.BNames) (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64)
            (A : List EntryModel) (D : backend.Data) (mb : Membership) (u : Bool)
            (Hk : backend.Data → IProp GF) (γA : ApplyNames) (gBoot : GName) (tag : Option Nat),
            ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ γ.cl.bootLen ≤ σ.commit ∧
              uint.nat i = A.length ∧ imageRestAtOn ρo.rd.kv γ.boot i A A D ∧
              imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
              (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
              (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
                go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk D)⌝ ∗
            srvRLogLb ⟨γ, [], W64 0⟩ A ∗
            mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
            (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
            confAt γ.cl (uint.nat i) mb ∗ confRowW γ.cl i D mb ∗
            bootSeal gBoot i ∗
            bootOkRK cfg γ id N dir σ Hs i A D ∅ b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) (γo := some γB)
              (rd := rd) (Pr := Pr ρo) (Hk := Hk) (HkOk := HkAt ρo γA) (qo := some q)
              (CIP := ciSaved gBoot γ.cl) (TM := TMs tag) ∗
            ⌜i = metaIdx D⌝ ∗ (∃ w : Loc, W.WOh γw w h σ Hs i) ∗ QdAt γA γd γf γB i0 D ∗ memStorCells (∅ : GMap Loc MemStorNamesRec)) }} := by
  have Hk0 : ρo.rd.kv.c0 = W64 0 := hPin.1
  haveI : Persistent (W.sdAt γw γd γf) := W.sdAt_persistent γw γd γf
  haveI : Persistent (memberReceipt R hG.goose_localGS γw γd) := by
    unfold memberReceipt memberInvU snapAvailR; infer_instance
  wp_start as ⟨Hcw, Hcd, #Hsd0, #Hrcpt, Htok, #Hzlg, Hfg, Hvoff, #Hro, Hrauth, HMc, #Htp, HLB, #HLkP, #HIr, #Hsrl, #Hkv⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iassumption
  ihave %Hlgnn := zapLoggerOk_ne_null cfg.Logger' $$ Hzlg
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  wp_auto_lc 8
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_join (iprop(True) : IProp GF) with [] as -
  · ihave #Hhpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
    · iPkgInit
    ihave Hsi : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%rs, #Hrs⟩, -⟩
    wp_apply hC.hUint as %f0 -
    wp_apply hC.hBytes as %hs -
    wp_apply hC.hStr as %f1 -
    wp_apply hC.hInt as %f2 -
    wp_apply hC.hStr as %f3 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hC.hWarn
    · iexact Hzlg
    wp_join_done
    itrivial
  · itrivial
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  -- (2) `TouchDirAll(cfg.DataDir)`
  obtain ⟨M, S, hTouch, hSnap, hBoot⟩ := H.dDirs
  have hT0 := hTouch γd γf .data
  simp only [DataDirSel.path, DataDirSel.ready] at hT0
  wp_apply hT0 $$ [Hcd] as %terr Ht
  · iframe Hcd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hcd⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access data directory: %w" : GoString) =
      go!"cannot access data directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access data directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- (3) `TouchDirAll(cfg.MemberDir())`
  wp_apply (hC.hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  have hT1 := hTouch γd γf .member
  simp only [DataDirSel.path, DataDirSel.ready] at hT1
  wp_apply hT1 $$ [Hcd] as %terr Ht
  · iframe Hcd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hcd⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access member directory: %w" : GoString) =
      go!"cannot access member directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access member directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- (4) `bootstrapSnapshot(cfg)`
  wp_apply (hSnap γd γf) $$ [Hcd] as %ss ⟨#Hss, Hcd⟩
  · iframe Hcd; try iframe #
  -- (5) `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hC.hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hC.hNRT _ _ Hcok.2.2.2.2.2.1) as %prt %perr Hprt
  icases Hprt with (%Hne | ⟨%Heq, #HprtOk⟩)
  · obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- (6) `wal.Exist(cfg.WALDir())`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  wp_apply (H.wExist γw γf) $$ [Hcw] as %hb ⟨%Hhb, Hcw⟩
  · iframe Hcw
  subst Hhb
  wp_auto
  -- (8) `wal.Unsaved(cfg.Logger, cfg.WALDir())`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
  · iframe DedicatedWALDirF
  wp_apply (H.wUnsaved γw γf) $$ [Hcw] as %ub %uerr ⟨%Hub, Hcw⟩
  · iframe Hcw; try iframe #
  try wp_auto
  wp_join at next with [unsaved uerr]
  · cases uerr with
    | nil =>
      have Hubf : ub = false := by
        cases ub
        · rfl
        · exact absurd ⟨rfl, rfl⟩ Hub
      subst Hubf
      wp_auto
      wp_join_done
    | ok ue =>
      wp_auto
      wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
      · iframe DedicatedWALDirF
      wp_apply hC.hStr as %f1 -
      wp_apply hC.hErr as %f2 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hC.hWarn
      · iexact Hzlg
      wp_join_done
  -- (12) `bootstrapBackend(cfg, true)`: saved-CI D1 at `(TMs, Pr, LkP, HkOk, q)`
  ihave Hlc12 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc1 $Hlc2]
  ihave Hlc34 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc3 $Hlc4]
  ihave Hlc56 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc5 $Hlc6]
  ihave Hlc78 := (lc_split (n := 1) (m := 1)).2 $$ [$Hlc7 $Hlc8]
  ihave Hlc14 := (lc_split (n := 2) (m := 2)).2 $$ [$Hlc12 $Hlc34]
  ihave Hlc58 := (lc_split (n := 2) (m := 2)).2 $$ [$Hlc56 $Hlc78]
  ihave HlcBoot := (lc_split (n := 4) (m := 4)).2 $$ [$Hlc14 $Hlc58]
  wp_apply (hBoot ρo N γw γd γf Lk Ir HN) $$ [Hfg Hvoff HlcBoot Hcd Hcw Hsd0 HLB] as %bkl %berr Hb
  · iframe Hfg Hvoff HlcBoot Hcd Hcw Hsd0 HLB; iframe #
    ipureintro; exact ⟨Hcok, hPin⟩
  icases Hb with (%Hne | Hb)
  · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
      cases berr with
      | nil => exact absurd rfl Hne
      | ok bi => exact ⟨bi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  icases Hb with ⟨%Heq, Hcw, %gBoot, %bk, %γA, %cil, %d, %Dn, %i0, %r, %so, %A, %u, %Hk, Hbk, %Hbk0, Hsnap, %Hshape, Hrec, %HsoLe, Hwbt,
    Hrows, Hnew, %hHkOk, #Hdb, #Hprov, HSD, HMR, %Himg, #HLb, #Hmv, #Hpair, Hconf, HQd⟩
  subst Heq
  obtain ⟨HbeT, HbD, Hm0eq⟩ := Hbk0
  obtain ⟨HiA, HI, HstOk, Hclaim, Hst, Hvot, Hcvl, Hcvi, Hrm⟩ := Himg
  wp_auto
  -- (14) `fileutil.IsDirWriteable(cfg.WALDir())`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD4
  · iframe DedicatedWALDirF
  wp_apply (H.wDirW γw γf) $$ [Hcw] as %werr ⟨%Hwe, Hcw⟩
  · iframe Hcw; try iframe #
  subst Hwe
  wp_auto
  -- (16) `bootstrapWALFromSnapshot(cfg, backend)` at `ciSaved gBoot`, `bootSeal`, `TMs r`, `q`, `(Pr ρo γA, Hk)`
  wp_apply hC.hInfo
  · iexact Hzlg
  wp_apply (walFromSnapR_wpQS R W WOc CR CU cfg id γ H.wOpen H.wToC hCU H.wRows hC.hBCSSlot hC.hInfo hC.hIDStrP hC.hStr
      hC.hUint64 hC.hGCh hC.hGTh hC.hSRT Hfnc Hns N bkl bk so γw γd γf r gBoot (TMs r) γA q cil d Dn i0
      (iprop(∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) Lk Ir
      (fun _ _ => iprop(True)) HbD Hm0eq (walkR.on_membersDecode d HI) Hshape HsoLe (Pr ρo γA) Hk)
    $$ [Hbk Hsnap Hrec Hcw Hrows Hnew HMR HSD]
    as %bwl ⟨%v, %h, %σ, %Hs, %cid, Hbw, %Hv, Hbk, Hrows, Hnew, HrOk, Harea, HRR, %Hσ, HWOh, -⟩
  · iframe Hbk Hsnap Hrec Hcw Hrows Hnew HMR HSD Hsrl; iframe #
  ihave Hnew := bootBackendNewInQTM_to_M (TMs r) N γA d Dn (some i0) Ir (Pr := Pr ρo γA) (Hk := Hk) $$ Hnew
  obtain ⟨Hvlg, Hvhw⟩ := Hv
  obtain ⟨Hrf, Hb0, Hbi, Hic, Hit, HbLc⟩ := Hσ
  icases bootBackendRowsRAtXQS_pure cfg bk gBoot (TMs r) γA q cil d γ.cl σ.hs.Term' _ Lk $$ Hrows with ⟨Hrows, %Hbe⟩
  obtain ⟨Hbe1, HbeM, HbeR, HbeC⟩ := Hbe
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iunfold walRecRows at HRR
  icases HRR with ⟨⟨%co, Hsnap⟩, #Hmeta, #Hhs, #Hez⟩
  try wp_auto
  -- (18) `bootstrapCluster(cfg, bwal, prt)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hProbe : runProbe cfg (QdAt γA γd γf d.γB i0 Dn) := by
    iintro %Φ Hpre Hpost
    iapply (H.dProbe γA γd γf d.γB i0 Dn) $$ Hpre
    inext
    iintro %e ⟨He, Hq⟩
    iapply Hpost
    iframe He
    iright; iexact Hq
  have hClusT := hC.hClus cfg _ (hC.hWith cfg _ hProbe) bwl prt (DFrac.own 1) v DFrac.discard
    (snapshotMetadata.mk id cid) Hbwnn Hvhw
  wp_apply hClusT $$ [HQd Hbw] as %c %cerr ⟨Hbw, -, Hc⟩
  · iframe HQd Hbw Hmeta; try iframe #
    ipureintro; exact ⟨Hlen, Hwne⟩
  icases Hc with (%Hne | ⟨%Heq, HQd, %bc, Hc, %Hbc, Hcb⟩)
  · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    iunfold bootBackendNewMTM at Hnew
    icases Hnew with ⟨Hnew, -⟩
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HB, #HSC, Hleft, -⟩
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ (Pr ρo γA) $$ HB
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (TMs r γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True))))
        (Pr ρo γA) d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  obtain ⟨Hbcid, Hbcrm⟩ := Hbc
  wp_auto
  -- (19) `bootstrapStorage(cfg, backend, bwal, cluster)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hStorT := hC.hStor cfg bkl bwl c Hbwnn
  wp_apply hStorT as %sl Hs
  · iframe #
  -- (20) `cluster.Finalize(cfg, s)` at `(TMs r, Pr ρo γA, Hk)`
  have Himgok : membership.clusterImageOk (schema.withMemBkts (backend.rbData d.P Dn))
      (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem :=
    walkR.on_clusterImageOk_mem d.P HI (schema.kb_RB d _ (by decide)) (schema.kb_RB d _ (by decide))
      (schema.kb_RB d _ (by decide)) (ms := (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem)
      (by rw [Hk0]; exact Hcvi)
  have Hfo := restMemAt_finalizeOk ps γ.boot A id (min (uint.nat (metaIdx Dn)) γ.boot.length) Hst Hlog Hpsnd Hidps
  iunfold bootBackendNewMTM at Hnew
  icases Hnew with ⟨Hnew, Hck⟩
  have hFinT := hFinPr cfg U c sl bc (bootstrappedStorage.mk bkl bwl) bk v d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (TMs r γA.ph γB d.P (Ir γB) (fun _ => iprop(True)))) N Dn (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
      (DFrac.own 1) id cid (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem
      (membership.memUrls (memBoot γ.boot)) (some i0) (fun _ => Pr ρo γA) (fun _ => Hk)
      (fun h => by rw [Hvhw] at h; cases h) (fun _ => ⟨HbeT, Himgok, Hfo.1, Hfo.2.1, Hfo.2.2, Hvot⟩)
      Hbe1 HbeM HbeR HbeC
  simp only [Hvhw, ↓reduceIte] at hFinT
  wp_apply hFinT $$ [Hc Hs Hbk Hbw Hnew Hwbt Hcb] as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, #HnNC, Hfin⟩
  · iframe Hc Hs Hbk Hbw Hnew Hwbt Hcb; try iframe #
    iapply hRbUpd ρo γA (backend.rbData d.P Dn)
  rw [walkR.on_withMemBkts HI] at *
  icases Hfin with (%Hne | ⟨%Heq, Hdone⟩)
  · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    iunfold bootNewPostIn at Hnew
    icases Hnew with ⟨#HB, #HSC, Hleft, -⟩
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ (Pr ρo γA) $$ HB
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (TMs r γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True))))
        (Pr ρo γA) d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  -- (2026-12-22) the version field's tie at the rest model's buckets, as the image's
  ihave Hdone := bootClusterDoneR_bk (bk' := (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).bk) (fun hv => by
    have h := walkR.on_clusterVerIn d.P HI (schema.kb_RB d _ (by decide)) (min (uint.nat (metaIdx Dn)) γ.boot.length) hv
    rw [Hk0] at h; exact h) $$ Hdone
  try wp_auto
  -- (22-25) conf state from backend members at `(TMs r, Pr ρo γA, Hk)`
  icases snapCC_meta_open v.snapshot' _ $$ Hsnap with ⟨%pm, %Hsnn, Hsmeta, Hsm, Hsclose⟩
  rw [show decide (v.snapshot' = null) = false from decide_eq_false Hsnn]
  try wp_auto
  rw [Hbe1]
  wp_apply (bootRestartG.confState_wp hC.hBCS Hbnd cfg.Logger' d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (TMs r γA.ph γB d.P (Ir γB) (fun _ => iprop(True)))) N Dn (some i0)
      (walkR.on_membersDecode d HI) HbeM HbeR (fun _ => Pr ρo γA) (fun _ => Hk))
    $$ [Htok Hnew] as %csv ⟨Htok, Hnew, %keys, ⟨%Hkeys, %Hknd, %Hcsv⟩, Hvs, Hls⟩
  · iframe Htok Hnew; try iframe #
    ipureintro; exact Hlgnn
  icases smCC_setCS pm _ $$ Hsm with ⟨%pc, %Hpmnn, Hpc, Hset⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hslnn⟩
  iStructNamedSuffix Hbw "W"
  iStructNamedSuffix Hs "S"
  wp_auto
  ihave Hcs0 := csOwn_of_struct cs_ptr csv.Voters' csv.Learners' _ _ ⊤ $$ [cs Hvs Hls]
  · isplitl [cs]
    · rw [← Hcsv]; iexact cs
    iframe Hvs Hls
  imod Hcs0
  icases csOptCC_of_ownCSM cs_ptr _ $$ Hcs0 with ⟨%cc, Hcc, %Hccm⟩
  ihave Hsm := Hset $$ %cs_ptr %(some cc) Hpc Hcc
  wp_apply (hC.hGI pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; simp only [smOptCC]; iexact Hsm
  wp_apply hC.hUint64 as %f0 -
  wp_apply (hC.hGT pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; iexact Hsm
  wp_apply hC.hUint64 as %f1 -
  ihave Hsm : smPtsCC pm (DFrac.own 1) (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) $$ [Hsm]
  · simp only [smOptCC]; iexact Hsm
  iunfold smPtsCC at Hsm
  icases Hsm with ⟨%pc', %pi, %pt, %-, Hpc, Hcc, Hpi, Hoi, Hpt, Hot, Hpb⟩
  wp_auto
  wp_apply (hC.hCSS pc' (DFrac.own 1) (some cc)) $$ [Hcc] as %str Hcc
  · iframe #; iexact Hcc
  wp_apply hC.hStr as %f2 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hC.hInfo
  · iexact Hzlg
  ihave Hsm : smPtsCC pm (DFrac.own 1) ⟨some cc, some σ.base.index', some σ.base.term', []⟩
    $$ [Hpc Hcc Hpi Hoi Hpt Hot Hpb]
  · iunfold smPtsCC
    iexists pc', pi, pt
    isplitr
    · ipureintro; exact Hpmnn
    iframe
  ihave Hsnap := Hsclose $$ %(SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) Hsmeta Hsm
  ihave Hsa := snapArg_of_cc v.snapshot' cc σ Hccm.2 $$ Hsnap
  ihave Hbw : (bwl ↦ v : IProp GF) $$ [lgW haveWALW wW stW entsW meta'W snapshotW]
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hs : (sl ↦ bootstrappedStorage.mk bkl bwl : IProp GF) $$ [backendS walS]
  · iapply typedPointsto_combine _ _ _ Hslnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  try wp_auto
  -- (26) `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hRaftT := hC.hRaft cfg U c bwl bc v (DFrac.own 1) (DFrac.own 1) DFrac.discard (snapshotMetadata.mk id cid) σ
    cc.model (DFrac.own 1) DFrac.discard (fun h => by rw [Hvhw] at h; cases h)
  simp only [Hvhw, ↓reduceIte] at hRaftT
  iapply wp_fupd
  wp_apply hRaftT $$ [Hbw Hsa] as %rl ⟨Hbw, %bv, Hr, Hraft, -, -, -⟩
  · iframe Hbw Hmeta Hsa Hhs Hez; try iframe #
    isplitr
    · ipureintro
      refine ⟨Hcok.2.2.2.2.1, fun h => Hps0 (h ▸ Hidps), ?_, ?_⟩
      · rw [Hid]; exact HidOk.1
      · rw [Hid]; exact HidOk.2
    ipureintro
    refine ⟨Hrf.1, by have := Hrf.2.1; omega, Hb0⟩
  have hpe : ps = bootGo.ps U cfg.InitialClusterToken' := Hvs.symm.trans Hvsb
  have hsort := restMemAt_idsSorted γ.boot A ps (min (uint.nat (metaIdx Dn)) γ.boot.length) Hst Hlog Hpsnd (by
      rw [hpe]; exact bootGo.ps_lt U _ (by rw [← hpe]; exact Hpsnd))
  have hcs : v3ConfStateIs Dn cc.model := by
    rw [Hccm.1]
    exact v3ConfStateIs_of_keys Dn (backend.rbData d.P Dn) (walkR.on_membersDecode d HI)
      (rbData_members d Dn) keys Hkeys Hknd
  icases bootRaftBuiltR_fresh ∅ _ _ _ _ _ $$ HMc Hraft with ⟨%hM, HMc, Hraft⟩
  ihave Hrows : bootBackendRowsRAtXQS cfg bk gBoot (TMs r) γA q cil d γ.cl σ.hs.Term' (bootPathRow cfg d.γB.db (some i0)) Lk rd
    $$ [Hrows]
  · simp only [bootPathRow]; iexact Hrows
  ihave Hok := bootRestartG.okRKQS hC.hRows cfg γ id N dir σ Hs (metaIdx Dn) A Dn ∅ _ _
    (bootstrappedStorage.mk bkl bwl) bk v bc bv gBoot (TMs r) γA cil d cid cc.model ps h i0
    hM ⟨Hpsne, Hpsnd, Hps0, Hidps, Hvs, Hlog⟩ hsort (restMemAt_dir γ.boot A ps _ dir Hst Hlog Hpsnd Hdir)
    (memBootUrls_dir ps γ.boot dir Hlog Hdir) rfl Hbcid Hbcrm
    hcs HbD Hm0eq Lk Ir (rd := rd) (some d.γB) (fun _ h => Option.some.inj h)
    (Pr := Pr ρo) (Hk := Hk) (HkOk := HkAt ρo γA) (hHkOk := hAt _ _ _ _ hHkOk) (q := q)
    $$ [«$r0» Hs Hbk Hbw Hc Hr HrOk Harea Hraft Hrauth Hdone Hrows Hnew Hck]
  · iframe «$r0» Hs Hbk Hbw Hc Hr HrOk Harea Hraft Hrauth Hdone Hrows Hnew Hck; iframe Hss HprtOk
    ipureintro; exact Hlen
  imod Hok with ⟨#Hseal, Hok⟩
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; rfl
  icases Hconf with ⟨%mb, Hca, Hrw⟩
  iexists d.γB, i0, h, σ, Hs, metaIdx Dn, A, Dn, mb, u, Hk, γA, gBoot, r
  iframe Hseal Hok HLb Hmv Hpair Hca Hrw HQd HMc
  isplitr
  · ipureintro
    exact ⟨Hbi, Hic, HbLc, HiA, HI, HstOk, Hrm, Hclaim⟩
  isplitr
  · ipureintro; rfl
  iexists v.w'; iexact HWOh

end walkMain

end Skel
end etcd_dist
end EtcdGrove
end Perennial
