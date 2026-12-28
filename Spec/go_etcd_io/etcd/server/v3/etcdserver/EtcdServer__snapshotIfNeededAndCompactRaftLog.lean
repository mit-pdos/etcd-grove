/-
`s.snapshotIfNeededAndCompactRaftLog(ep)` (`server.go`). Lean-first (no Rocq counterpart); the request path's unit 4b
(2026-10-13).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedOn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__snapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRmSup

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `s.snapshotIfNeededAndCompactRaftLog(ep)`, by the apply thread: if a disk or in-memory
snapshot is due, `snapshot` and `compactRaftLog`; the applied index, term and conf state, the KV and
the backend are left as they are, the protocol's state keeps `loopOk` and `ciEff`. The applier row
in the environment's auth mode (`srvApplyKVM`, the model's auth state `sa` on; `specOff`
and `specOn` its corollaries), kept. It takes what `snapshot` takes (`isServerM`, `srvSnapDisk`,
`appliedAtLeast`, `srvSnapDirR` with its removal facts' supply (`srvRmSup`, consumed after the commit; d4-hSC lentstart, 2026-12-11, ledger: until then `srvSnapDir` with the removal counter at least `ai`, restart S6a), the server's KV over the store, `srvSnapStor`, the consistent index past `ai`,
`releaseOk`, `walSaveOk`, the WAL's open token) and the node's applied index past `ai`
(`compactRaftLog`'s).

(2026-10-30, the repair: snapshots allowed; stage P's decision B1 split it into a no-snapshot
spec, whose proof closed the snapshot branch with SNAPSHOT-SORRY #11, and this one, then `specFull`;
2026-10-31, #11: `applyAll` uses this one, the other is gone. The snapshot track's S6: until then
the KV commit contract with `RC`, post `RC ∨ RC'`.) -/
abbrev EtcdServer.snapshotIfNeededAndCompactRaftLog.specBatch
    (link : ReadNames → GName → TLink GF := fun γr lw => srvLink γr.raft.raft lw)
    (raw : ReadNames → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    -- (I-L; D1b, 2026-12-14; ledger) the server's batch-lock data family (`isServerM`'s `TMs`)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    -- (ledger "Amendment D1 held family, layer 2") the hook lock's held family (`isServerM`'s `TMh`; default the lock's)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl) : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (γw : GName) (γ : ApplyNames) (ci : Loc) (b : GoInterface) (γr : ReadNames)
    (ep : Loc) (st : ApplyState) (ai at' : w64) (cs : Loc) (a t : w64) (x : apply.ApplyKV)
    (ms : Loc) (γs : MemStorNames) (nk : GName) (γp : WTNames) (w : Nat)
    (TM : MetaCI → IProp GF) (ρ : ReqNames)
    (sa : auth.AuthState) (q : Qp) (γn : RNNames GF) (Rm : w64 → IProp GF) (Rt : IProp GF) (Own : w64 → IProp GF) (Cb : Nat → IProp GF) (Hn : IProp GF) (rt : w64) (k0 : Nat),
  loopOk γ st ai →
  -- (2026-10-30, the repair: snapshots allowed) what `snapshot` takes (its spec, lean's
  -- `specFull`): the consistent index past `ai`, `Release` not failing
  uint.Z ai ≤ uint.Z (ciEff γ st.k) → storage.snapOpensOk →
  -- (2026-10-31, the snapshot track: what certifying the snapshot takes) fewer than `2^61` voters
  GMap.size γr.raft.raft.cfg < 2 ^ 61 →
  -- (2026-11-03, R2b-1 stage 5) the raft wrapper's names the server's raft's, at a fresh start
  -- (`snapshot`'s)
  γn.node = γr.raft.raft → γr.raft.pre = [] →
  -- (auth-lease S4, 2026-11-16, L1 option 1) in the cluster's no-snapshot mode the applied index
  -- within the write tokens taken (each applied entry takes one, and no snapshot is installed), so
  -- below the receipts' bound, which `SnapshotCatchUpEntries` bounds (`isServerApplyAll`): the
  -- compaction is at index `1` (`compactRaftLog`'s)
  (clusterNoSnap γr.raft.raft.cl → uint.nat ai ≤ w) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      -- (keepfix (c) step 1) the apply thread's mirror of the raft term field, given back (`ConsistentIndex`'s)
      ciRaftTerm γ.ci rt ∗
      isServerM s γ ci TM E ρ γr (Lk := link γr ρ.lw) (PrW := raw γr γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) ∗
      srvSnapDisk s γr ∗ appliedAtLeast γr ai ∗
      -- (restart S6a; d4-hSC lentstart) `snapshot`'s `Release`'s directory at the removal facts `Rm`, supplied
      -- after the commit (`srvRmSup`), the supply's resource `Rt` given back
      srvSnapDirR γn.node γn.id s Rm ∗ Rt ∗ srvRmSup E ai Rm Rt Own Cb Hn ∗
      (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗ srvSnapStor ms γs γr nk ai at' ∗
      isServerApplyAll s γr ∗ srvWTPool E γp ∗ srvWTTaken γp.cnt w ∗ srvSnapState s ep ms γs ai (W64 0) ∗
      srvSnapFrozen γs (uint.nat ai) ∗
      -- (2026-10-31) `ep.confState` the applied members' at `ai` (or nothing applied: no snapshot is due at `0`; C2,
      -- member-start lead 17: from the generation's `k0` recovered boot members, until then the voters'), the
      -- entry at `ai` frozen at `at'` (`snapshot`'s)
      (⌜uint.Z ai = 0⌝ ∨ epCsCfg γr k0 ai cs) ∗ srvFrozenTerm γs ai at' ∗
      -- (D19i part 1; 2026-10-30, the repair: in place of the storage's floor) the node's (on the storage of key `nk`)
      -- applied index past the applied index (`raftAdvancedC`'s, `Compact`'s `J.B`)
      (letI := srvStor (GF := GF) γr.raft.raft; nodeAppliedLb γr.raft.raft.cl nk (uint.nat ai)) ∗
      epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at' ∗ epConfState ep cs ∗
      applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciApplying ci a t ∗ srvLgReader s ∗ srvApplyKVM s E γw γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
      rnWalTokA γn (srvRAddr s) q Own Cb Hn ∗ rnWalHanded γn (uint.nat ai) ∗
      -- (strict M1, 2026-11-06) the thread's token (`snapshot`'s, for `KV.Commit.contract`)
      apply.applyTok E ∗
      -- (AR-9, 2026-12-02) the consistent index's load supply, beside `loopOk` (`snapshot`'s)
      -- (I-L; option (b) C1, 2026-12-14) the load row at the mirror (`snapshot`'s)
      ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st rt }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"snapshotIfNeededAndCompactRaftLog"))
      (Val #ep))
  {{ RET #(); ciRaftTerm γ.ci rt ∗ Rt ∗ ∃ st' : ApplyState, srvSnapState s ep ms γs ai (W64 0) ∗ srvSnapFrozen γs (uint.nat ai) ∗
      epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at' ∗ epConfState ep cs ∗
      applyThreadOpt γ qo st' ∗ applyBackend γ ci b ∗ ciApplying ci a t ∗ srvLgReader s ∗ srvApplyKVM s E γw γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗ rnWalTokA γn (srvRAddr s) q Own Cb Hn ∗ apply.applyTok E ∗ ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st' rt ∗ ⌜loopOk γ st' ai ∧ ciEff γ st'.k = ciEff γ st.k⌝ }}

/-- (2026-11-01, J8a-5) **Nothing due** (after a snapshot's install, `applyAll.specSnapM`): with the
disk and in-memory snapshot indices at the applied index `ai` (and `ai + memorySnapshotCount` not
wrapping), neither snapshot is due, and the function returns at once. -/
abbrev EtcdServer.snapshotIfNeededAndCompactRaftLog.specNoop : Prop :=
  ∀ (s : Loc) (γr : ReadNames) (ep : Loc) (ai : w64),
  uint.Z ai + 100 < 2 ^ 64 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerApplyAll s γr ∗ srvFS s ∗
      epAppliedIAddr ep ↦ ai ∗ epDiskSnapAddr ep ↦ ai ∗ epMemSnapAddr ep ↦ ai }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"snapshotIfNeededAndCompactRaftLog"))
      (Val #ep))
  {{ RET #(); srvFS s ∗ epAppliedIAddr ep ↦ ai ∗ epDiskSnapAddr ep ↦ ai ∗ epMemSnapAddr ep ↦ ai }}

/-- **`snapshotIfNeededAndCompactRaftLog`'s spec** (J8b, 2026-11-01): both cases, after a batch (`specBatch`) and at the snapshot indices (`specNoop`), for the link. -/
abbrev EtcdServer.snapshotIfNeededAndCompactRaftLog.spec : Prop :=
  EtcdServer.snapshotIfNeededAndCompactRaftLog.specBatch (GF := GF) (hG := hG) ∧
    EtcdServer.snapshotIfNeededAndCompactRaftLog.specNoop (GF := GF) (hG := hG)

end spec

end EtcdGrove
end Perennial
