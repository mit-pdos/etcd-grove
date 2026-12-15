/-
`(*EtcdServer).apply(es, ep, raftAdvancedC)` (server.go): the apply loop over a batch of
committed entries. Lean-first (no Rocq counterpart); see `InvApplier.lean`, `InvApply.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvGoAttach
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApRes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HookAt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.apply(…)` in the auth modes `P`, at a restart point** (R2d'a swap batch 3, 2026-11-06:
until then `spec` was the first-start form, with the corollaries `ModeSpecs.lean`'s `specOff`/`specOn`;
the restart form was `ApplyR.lean`'s `specROff` and `ApplyROn.lean`'s `specROn`, now one statement
over the environment's mode). `spec` is `specAt (· ≠ .any)`; the proof's two arms are `specAt` at
`.off` and at `on _`.

Go's rows at Go's log `A` (the log raft handed this incarnation): the batch from `f0`, Go's index
`f0 - 1` (`kvBatchR`), `loopOk`, the returned index and term. The ghost rows at the ghost log
`ghostOf rp A` (`RestReplay.lean`): the applied index `g` and its log, the KV model, `ep.confState`'s
voters, the view, the membership resource; the rest buckets `srvRestR` (the replay arm inside the
window). At the pin `673da07c8` (`server.go:1922-1972`) the entries at or below the effective
consistent index are replayed v2-only (`shouldApplyV3` false): the ghost rows stay
(`setAppliedIndex`'s replay case), the rest buckets' image takes the attribute writes
(`restEntryV2`), and the replay closes on the model when Go's log reaches the backend's
(`restReplay_closeI`). The view's premise at the ghost index (`dvOk … (g + 1)`, Q19). **A first
start** (`rp = RestartPt.first`, `g = f0 - 1`) is the old first-start text: `ghostOf_first`,
`srvRestR_first`, `kvBatchR_first` (given `ai0 ≤ ciEff`, which a first start's `ai0 = 0` gives), and
the ghost index's equation `uint.Z (f0 - 1) = ai0 + |A|` (`kvBatch`'s).

The rows that differ by the mode, at `E.authOn`: the server's view (`isServerM`), the committed log's
shapes (`logShapeM`: with auth on, an admitted admin request too), the applier state (`srvApplyKVM`,
at the model's auth state `sa`, unconstrained off), the apply thread's model (`kvAppliedM`, from
`srvAuthSt0`). **With auth on** (only): the
receipts' bound (auth-lease S3c, 2026-11-15: until then also the server's lessor finding no lease, `srvLessorNilM`), and the rights to issue tokens at the consistent index (`srvTokRights`, `True` off),
at the new consistent index after. (2026-10-31, the snapshot track's S5) `ep.confState` reports the
voters once an entry is applied (`epCsAt`: the first is a validated conf change).

The contract (until swap batch 3, `ModeSpecs.lean`'s `apply.specOff`'s account, at `A` for the ghost
log): `s.apply(es, ep, rac)`, by the apply thread, on a non-empty batch of consecutive
committed entries from `f0` (`entriesFrom`), with the protocol's state `st` processed through
the larger of `ci` and `f0 - 1` (`loopOk`): each entry at or below `ci` is replayed with no
backend writes (`ApplyV2storeOnly`), each above is applied (`ApplyBoth`), and afterwards
`ci` and the processed-through index are both the larger of the old `ci` and the last index
`L`, which it returns with its term. So no entry's writes are applied twice, and none above
`ci` is skipped. **The KV** (the apply package's unit 3): the apply thread's applier state goes
from `x` to `x'` by `entriesStep c ms x x'` (`c` the consistent index the batch starts at: each
normal entry applied by `apply.Apply`, with `v3` iff above `c`), under `logShape ms` (each
normal entry's request meets its premise wherever the size clauses hold; the apply thread's log
is small, `srvApplyKV_small`, so they hold at the state each entry meets: D19c's move,
2026-10-18; until then `entriesOk c ms x`, the premise at every state the batch can reach). **The wait** (unit 2 of the
request path): `batchWaitOk` (each normal entry's id claimed for its data; each conf change's id,
`ccIdOf`, no KV request's registration), so every `Trigger` meets the registry's contract. **The
applied index** (the request path's unit 4b): the apply thread's half of the ghost applied index
(`srvAppliedOwn γr`) goes from `f0 - 1` to the last index, each `setAppliedIndex` depositing the KV
log after its entry, so the last index's log is `x'.log` (`appliedLogAt`); since 2026-10-14 (unit
C2a) from the log applied through `f0 - 1` the KV's (`appliedLogAt γr (f0 - 1) x.log`), with each
entry committed (`batchCommittedIdx`: raft's batches, `rnApP`), each entry's log deposited ahead
of its result (`applyEntryNormal`'s `srvAppliedPre`). **The KV model** (2026-10-14, unit T1): the
apply thread at the committed raft log `A` through `f0 - 1` (`kvApplied`), the batch committed after
it (`kvBatch`), at `A ++ ms` after. **The write budget**
(2026-10-13, unit 6): one write token of the store per entry, spent (a conf change's is wasted);
since D19b (2026-10-18) taken from the budget `srvWTPool E` with a time receipt of the entry's
iteration, until then handed in (`txn.storeWTs E.γ ms.length`); (D22 J5, 2026-10-26) the count of
tokens taken goes from `w` to `w + ms.length` (`srvWTTaken`; until J5 from `f0 - 1` to the last
index, `srvWTAt`). **The stop** (D19m, 2026-10-18): it
returns `shouldStop = false`, since `applyConfChange` removes no member (`ccApplyOk`), so the
caller's `stopWithDelay` is never reached. **The driver's view** (D43 M3, 2026-10-25; raft's
dynamic mode): with a view `dv` (`dvOk`: no replay, the node at the server's decoder), the view
after `A` goes to the view after `A ++ ms`, each conf entry applied through `applyConfChange`;
without, nothing (raft's static mode, or no conf entry in the batch). **The membership** (D43
M5e, 2026-10-26): the apply thread's membership resource (`srvApRes`: the fields and the cluster
and transport `applyConfChange` writes) from `A` to `A ++ ms`. -/
abbrev EtcdServer.apply.specAt (P : auth.AuthMode → Prop)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    -- (I-L; D1b, 2026-12-14; ledger) the server's batch-lock data family (`isServerM`'s `TMs`)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    -- (ledger "Amendment D1 held family, layer 2") the hook lock's held family (`isServerM`'s `TMh`; default the lock's)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (b : GoInterface) (es : GoSlice) (ents : List Loc) (ms : List EntryModel) (f0 : w64) (ep : Loc) (cs : Loc)
    (rac : GoChan) (st : ApplyState) (a at0 : w64) (x : apply.ApplyKV) (γr : ReadNames) (k0 : Nat)
    -- (I-N; member-start lead 13) the driver's view's recovered boot members (`RNNames.k0`, the view row's)
    (kv : Nat) (rp : RestartPt) (A : List EntryModel) (γp : WTNames) (dv : Option NodeH) (w : Nat) (g : w64)
    (sa : auth.AuthState) (rt : w64),
  P E.authMode → receiptBound GF ≤ 2 ^ 48 →
  ms ≠ [] → entriesFrom f0 ms → loopOk γ st (f0 - 1) →
  uint.Z (f0 - 1) ≤ uint.Z (ciEff γ st.k) → logShapeM E.lm ms →
  logPutsOk ms →
  dvOk ρ.raft γr.kv.c0 dv (ciEff γ st.k) (g + 1) ms →
  -- (keepfix (c) step 1) the apply thread's mirror of the raft term field (given back), not 0: the batch
  -- runs after `applyAll`'s `SetRaftTerm`, and every entry's store (the hook's, the deferred
  -- `SetConsistentIndex`) is a triple at it
  rt ≠ W64 0 →
  -- (I-L; D67 layer 4b, lead 9) `ci.be` is the server's backend (`srvBeTie`): the post-lock hook's lent read
  srvBeTie E b →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ciRaftTerm γ.ci rt ∗
      isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls)
        (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) ∗ batchWaitOk ρ E ms ∗
      es ↦*□ ents ∗ entriesAt ents ms ∗
      applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciApplying ci a at0 ∗ epConfState ep cs ∗
      epCsAt ρ.raft kv (ghostOf rp A) cs ∗
      srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVM s E ρ.wait γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗ srvAppliedOwn γr g ∗
      appliedLogAt γr g x.log ∗ batchCommittedIdx γr ms ∗ srvWTPool E γp ∗
      srvWTTaken γp.cnt w ∗ srvFS s ∗
      kvAppliedM γr.raft γr.kv (ghostOf rp A) x sa ∗ srvRestRM E γr k0 rp A ∗
      kvBatchR γr (ciEff γ st.k) (f0 - 1) rp A ms ∗
      ⌜uint.Z g = uint.Z γr.raft.ai0 + (ghostOf rp A).length⌝ ∗
      dvView ρ.raft kv dv (ghostOf rp A) ∗ dvRes s ρ.raft dv (A ++ ms) ∗
      (match dv with | none => iprop(True) | some n => (letI := srvStor (GF := GF) ρ.raft.raft; nodeRunning n ρ.raft.raft.cl srvClusterN (1 : Qp).half)) ∗
      srvApRes s γr k0 (ghostOf rp A) ∗
      -- (C1's A1, 2026-10-28) the rights to issue tokens at the consistent index
      srvTokRights γr.raft E (ciEff γ st.k) ∗
      -- (AR-9, 2026-12-02) the consistent index's load supply, beside `loopOk`
      -- (I-L; option (b) C1, 2026-12-14) at the mirror: unloaded, the boot pair's CI predicate (`ciLoadSupC`)
      ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st rt ∗
      -- (I-L; option (b) layer B2, 2026-12-14) the batch's triple supply at the mirror (`ciTripSup`: the entries'
      -- triples, `applyEntryNormal`'s pre)
      ciTripSup (Tripc γr.raft.raft.cl) γr.raft.raft.cl rt ms }}
    (App (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"apply"))
      (Val #es)) (Val #ep)) (Val #rac))
  {{ (appliedt appliedi : w64) (shouldStop : Bool),
      RET (PairV (PairV #appliedt #appliedi) #shouldStop);
        srvFS s ∗ ciRaftTerm γ.ci rt ∗ dvView ρ.raft kv dv (ghostOf rp (A ++ ms)) ∗
        (match dv with | none => iprop(True) | some n => (letI := srvStor (GF := GF) ρ.raft.raft; nodeRunning n ρ.raft.raft.cl srvClusterN (1 : Qp).half)) ∗
        srvApRes s γr k0 (ghostOf rp (A ++ ms)) ∗
        (∃ (st' : ApplyState) (a' at' : w64) (csl : Loc) (g' : w64),
          applyThreadOpt γ qo st' ∗ srvTokRights γr.raft E (ciEff γ st'.k) ∗ applyBackend γ ci b ∗
          ciApplying ci a' at' ∗
          epConfState ep csl ∗ epCsAt ρ.raft kv (ghostOf rp (A ++ ms)) csl ∗ srvLgReader s ∗
          srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvAppliedOwn γr g' ∗
          srvWTTaken γp.cnt (w + ms.length) ∗
          (∃ (x' : apply.ApplyKV) (sa' : auth.AuthState), srvApplyKVM s E ρ.wait γ ρ.lw x' sa' (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
            ⌜entriesStep (ciEff γ st.k) (srvClaimsM γr A) ms x x'⌝ ∗ appliedLogAt γr g' x'.log ∗
            kvAppliedM γr.raft γr.kv (ghostOf rp (A ++ ms)) x' sa' ∗
            srvRestRM E γr k0 rp (A ++ ms)) ∗ ciLoadSupC (CIPc γr.raft.raft.cl γ.reg γ.dn) γr.raft.raft.cl γ st' rt ∗
          ⌜uint.Z g' = uint.Z γr.raft.ai0 + (ghostOf rp (A ++ ms)).length ∧
            (ms.getLast?).map EntryModel.index = some appliedi ∧
            (ms.getLast?).map EntryModel.term = some appliedt ∧
            loopOk γ st' appliedi ∧
            uint.Z (ciEff γ st'.k) = max (uint.Z (ciEff γ st.k)) (uint.Z appliedi) ∧
            shouldStop = false⌝) }}

/-- **`s.apply(…)`**, the loop in the environment's auth mode (`.any` excluded), at a restart point
(`specAt`; R2d'a swap batch 3, 2026-11-06: the restart form, which replaces the first-start form,
its instance at `rp = RestartPt.first`, `g = f0 - 1`; stronger than it at every caller with
`ai0 ≤ ciEff`, which every existing caller has: `applyAll` supplies `ai ≤ ciEff`). -/
abbrev EtcdServer.apply.spec
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    -- (I-L; D1b, 2026-12-14; ledger) the server's batch-lock data family (`isServerM`'s `TMs`)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    -- (ledger "Amendment D1 held family, layer 2") the hook lock's held family (`isServerM`'s `TMh`; default the lock's)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl) : Prop :=
  EtcdServer.apply.specAt (GF := GF) (hG := hG) (· ≠ .any) links prs qo CIPc Tripc HkS (TMsc := TMsc) (Chan := Chan) (TMsch := TMsch)

end spec

end EtcdGrove
end Perennial
