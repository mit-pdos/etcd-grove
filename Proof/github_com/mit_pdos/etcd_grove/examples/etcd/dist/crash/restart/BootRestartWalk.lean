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

end walkMain

end Skel
end etcd_dist
end EtcdGrove
end Perennial
