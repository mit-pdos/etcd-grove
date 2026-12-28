/-
`s.snapshot(ep, toDisk)` (`server.go`): the trust boundary (names-only). Lean-first (no Rocq
counterpart); the request path's unit 4b (2026-10-13).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyKVCore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapTake
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvSnapSend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRmSup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HookAt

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

/-- **`s.snapshot(ep, toDisk)`** (D22 J4b, 2026-10-27, as `specFull`, proved on lean; 2026-10-30,
the repair: the spec, in place of the trust-boundary axiom over the old storage token; 2026-10-31,
the snapshot track: proved again, the snapshot certified by `srv_snap_make`). It commits the
KV, creates a raft snapshot at the applied index in the `MemoryStorage`
(`CreateSnapshot(ep.appliedi, ep.confState, nil)`) and with `toDisk` saves it to the WAL, leaving
the apply thread's state as the old `spec` said; the storage's stored snapshot past `ai` afterwards
(`srvSnapState … ai ai`). What the body needs:
* the server's view (`isServer`: the logger, the member id, the consistent index's field) and
  `applyAll`'s (`isServerApplyAll`: `SnapshotCount`);
* with `toDisk`, `s.KV().Commit()`: the server's KV over the store (`txn.isKV`, `NewServer`'s) and
  the write budget (`srvWTPool`) for the commit's write-back, the writer's tokens lent by the
  applier row (`srvApplyKVCore_commit`; 2026-10-31, the snapshot track's S6: until then a contract
  `srvKVCommitOk kv RC RC'` with its `RC`, which no caller could give: the writer's tokens are the
  row's, which the spec also takes);
* `CreateSnapshot`'s premises (2026-10-30, the repair): the storage's invariant, the node's
  delivered log past `ai`, the cluster's registry and a committed log of length `ai` ending at
  `at'` (`srvSnapStor`), the frozen entry at `ai` (`srvSnapFrozen`, P8); (2026-10-31, the
  snapshot track, `notes/snapshot-sorries-plan.md`) and what certifying the snapshot takes
  (`snapshotCert_make_boot`): `ep.confState` the applied members' (`epCsCfg`), the frozen entry of term `at'`
  (`srvFrozenTerm`), `ai` positive, fewer than `2^61` voters;
* `verifyConsistentIndexIsLatest`'s check: the consistent index at least `ai`;
* with `toDisk`, the disk's storage (`srvSnapDisk`: `SaveSnap`) with the applied index at least
  `ai`, `Release`'s directory at its removal facts `Rm` (`srvSnapDirR`; restart S6a: until then a part
  of `srvSnapDisk`, the facts from the applied index), the facts below `ai` from a supply consumed
  after the commit (`srvRmSup`, its witness the commit's synced data at a consistent index at least
  `ai`, the caller's resource `Rt` given back; d4-hSC lentstart, 2026-12-11, ledger: until then the
  server's removal counter past `ai` at entry, `srvSnapDir s γm ∗ monoNatLbOwn γm ai`, which a lent
  start's store gives only after the commit), and `Release` not failing (`storage.releaseOk`, as
  `applySnapshot`'s `snapOpensOk`).
The applier row is `spec`'s, `srvApplyKVCore` (E3p; merged onto lean 2026-10-27). -/
abbrev EtcdServer.snapshot.spec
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
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (γw : GName) (b : GoInterface) (ep : Loc)
    (st : ApplyState) (ai at' : w64) (cs : Loc) (a t : w64) (x : apply.ApplyKV) (toDisk : Bool)
    (ms : Loc) (γs : MemStorNames) (nk : GName) (sl : w64) (γp : WTNames) (ua : GoInterface) (q : Qp)
    (γn : RNNames GF) (Rm : w64 → IProp GF) (Rt : IProp GF) (Own : w64 → IProp GF) (Cb : Nat → IProp GF) (Hn : IProp GF) (rt : w64) (k0 : Nat),
  -- (wal-link L3, 2026-11-19: until then `storage.releaseOk`) the snapshot directory's reads not failing
  -- (`snapOpensOk`, whose `dirReadOk` covers `Release`)
  loopOk γ st ai → uint.Z ai ≤ uint.Z (ciEff γ st.k) → storage.snapOpensOk →
  -- (2026-10-31, the snapshot track: what `snapshotCert_make` takes) an entry applied, the voters
  -- fewer than `2^61` (`SnapListsOk`)
  0 < uint.Z ai → GMap.size γr.raft.raft.cfg < 2 ^ 61 →
  -- (wal-link L3, 2026-11-19: until then the premise `storage.walSaveOk`, the WAL's write not failing, which
  -- the run's no-I/O-error semantics now gives)
  -- (2026-11-03, R2b-1 stage 5) the raft wrapper's names the server's raft's, at a fresh start (no
  -- log before the wrapper's: the snapshot's index is the applied log's length)
  γn.node = γr.raft.raft → γr.raft.pre = [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      -- (keepfix (c) step 1) the apply thread's mirror of the raft term field, given back (`ConsistentIndex`'s)
      ciRaftTerm γ.ci rt ∗
      isServerM s γ ci TM E ρ γr (Lk := link γr ρ.lw) (PrW := raw γr γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) ∗
      isServerApplyAll s γr ∗
      srvSnapState s ep ms γs ai sl ∗ srvSnapFrozen γs (uint.nat ai) ∗ (letI := srvStor (GF := GF) γr.raft.raft; nodeAppliedLb γr.raft.raft.cl nk (uint.nat ai)) ∗
      srvSnapStor ms γs γr nk ai at' ∗ srvSnapDisk s γr ∗ appliedAtLeast γr ai ∗
      -- (restart S6a; d4-hSC lentstart) `Release`'s directory at the removal facts `Rm`, the facts below `ai`
      -- supplied after the commit, the supply's resource `Rt`
      srvSnapDirR γn.node γn.id s Rm ∗ Rt ∗ srvRmSup E ai Rm Rt Own Cb Hn ∗
      -- (2026-10-31) `ep.confState` the applied members' at `ai` (C2, member-start lead 17: from the generation's
      -- `k0` recovered boot members; until then the voters'), the entry at `ai` frozen at `at'`
      epCsCfg γr k0 ai cs ∗ srvFrozenTerm γs ai at' ∗
      (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗ srvWTPool E γp ∗
      epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at' ∗ epConfState ep cs ∗
      applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciApplying ci a t ∗ srvLgReader s ∗
      srvApplyKVCore s E γw γ ρ.lw x ua (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
      -- (2026-10-31) the WAL open (the apply thread's share of it); (2026-11-03, R2b-1 stage 5) with
      -- its token, and the log handed at the WAL's `Save`s at least `ai` long (`raftAdvancedC`'s)
      rnWalTokA γn (srvRAddr s) q Own Cb Hn ∗ rnWalHanded γn (uint.nat ai) ∗
      -- (strict M1, 2026-11-06) the thread's token, `KV.Commit.contract`'s; (R4, 2026-11-07) with a
      -- reader token of the store, the commit's too (`apply.applyTok`)
      apply.applyTok E ∗
      -- (AR-9, 2026-12-02) the consistent index's load supply, beside `loopOk`
      -- (I-L; option (b) C1, 2026-12-14) the load row at the mirror (`ciLoadSupC`)
      ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st rt }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"snapshot")) (Val #ep))
      (Val #toDisk))
  {{ RET #(); ciRaftTerm γ.ci rt ∗ Rt ∗ ∃ st' : ApplyState, srvSnapState s ep ms γs ai ai ∗ srvSnapFrozen γs (uint.nat ai) ∗
      epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at' ∗ epConfState ep cs ∗
      applyThreadOpt γ qo st' ∗ applyBackend γ ci b ∗ ciApplying ci a t ∗ srvLgReader s ∗ srvApplyKVCore s E γw γ ρ.lw x ua (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
      rnWalTokA γn (srvRAddr s) q Own Cb Hn ∗ apply.applyTok E ∗ ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st' rt ∗
      ⌜loopOk γ st' ai ∧ ciEff γ st'.k = ciEff γ st.k⌝ }}

end spec

end EtcdGrove
end Perennial
