/-
The vocabulary of `bootstrappedWAL.catchUpWithBackend.spec`'s write path (M5 bootfix step 3, 2026-12-10, coordinator-E
#84 7593263548; ledger 2026-12-10, "`catchUpWithBackend.spec` restated"): the hard state catch-up writes
(`catchUpHS`), Go's `inLog` (`catchUpInLog`), the whole share of the open WAL handle (`catchUpShare`) and the write kit
a caller gives once the backend is known to be ahead (`catchUpKit`). Go: `server/etcdserver/bootstrap.go:782-841` at the
etcd fork.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.openWALFromSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.buildConfStateFromV3store

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **The hard state catch-up writes** (`bootstrap.go:808-811`): `hs`'s term and vote, the commit `ci`; when
`max(ciTerm, rt)` is above `hs`'s term, that term and no vote. -/
def catchUpHS (hs : HardStateM) (ci ciTerm rt : w64) : HardStateM :=
  let t := if uint.nat ciTerm < uint.nat rt then rt else ciTerm
  if uint.nat hs.Term' < uint.nat t then HardStateM.mk t (W64 0) ci
  else HardStateM.mk hs.Term' hs.Vote' ci

/-- **Go's `inLog`** (`bootstrap.go:803-806`): the WAL's entries `ents` (above the snapshot `so`'s index `snapi`) are
not empty, `snapi < ci ≤` the last one's index, and the entry at `ci` has the term `ciTerm`. -/
def catchUpInLog (so : Option SnapC) (ents : List EntryM) (ci ciTerm : w64) : Prop :=
  ∃ e : EntryM, ents.getLast? = some e ∧
    uint.nat (snapPairOf (so.map SnapC.model)).1 < uint.nat ci ∧ uint.nat ci ≤ uint.nat e.Index' ∧
    (ents[uint.nat ci - uint.nat (snapPairOf (so.map SnapC.model)).1 - 1]?).map (·.Term') = some ciTerm

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The whole share of an open WAL handle** `wl` in the area `a`, of names `γ` (ledger 2026-12-10, Round 9, E #84
7594322270): the shared handle at share `1` (`walOpenWS`), the purge right, the area's invariants and the client's half
of the call permission: what `Save`, `Sync`, `SaveSnapshot` and `Close(.shared)` take. The robust caller's
`storage.walOpen h 1 ∗ walPurgeRight h` with its area share's half (`γ := h.γ`). -/
def catchUpShare (wl : Loc) (a : WalA GF) (inj : go.BasicIntoValInj) (γ : WalFs.WalShN) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := inj
  iprop(WalFs.walOpenWS a.Sio walSrvP walSrvMr wl a.dir γ 1 ∗ WalFs.walPurgeW wl a.dir ∗
    WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)

/-- **The write kit of `catchUpWithBackend`** (see the file header and the spec), given by the caller once the backend
is known to be ahead at `(ci, ciTerm)` with raft term `rt`: the logger, the WAL's old snapshot (lent) and entries
(contiguous above the snapshot), the handle's whole share (names `γ`), and the `∧` of case (A)'s update (`Save(st, nil)`)
and case (B)'s resources: the index bound, the backend `buildConfStateFromV3store` reads (holding a member: the
snapshot record's conf state is then not empty, as `walSrvMr`'s encoding needs; ledger 2026-12-10, Round 8), and, for the members' keys it
returns (`md`), the snapshot record's size bound, the chained updates of `SaveSnapshot`, `Save` and `Close` (each fed by
the previous commit), and `reopenK`, the caller's proof of the reopen `openWALFromSnapshot(cfg, sn)`. -/
def catchUpKit (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bw : bootstrappedWAL) (hs : HardStateM)
    (be : GoInterface) (a : WalA GF) (inj : go.BasicIntoValInj) (γ : WalFs.WalShN) (sdq : DFrac) (so : Option SnapC)
    (esL : List Loc) (ents : List EntryM) (ci ciTerm rt : w64) (Qsv : HardStateM → WalDur → IProp GF)
    (Qsn : SnapshotMetadataM → WalDur → IProp GF) (Qcl : WalDur → IProp GF)
    (KB : Loc → Loc → GoSlice → Loc → Loc → IProp GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := inj
  iprop(zapLoggerOk cfg.Logger' ∗ snapOptCC bw.snapshot' sdq so ∗ bw.ents' ↦*□ esL ∗
    WalFs.walEntsIn walSrvP esL ents ∗
    ⌜∀ (k : Nat) (e : EntryM), ents[k]? = some e →
      uint.nat e.Index' = uint.nat (snapPairOf (so.map SnapC.model)).1 + k + 1⌝ ∗
    catchUpShare bw.w' a inj γ ∗
    ((⌜catchUpInLog so ents ci ciTerm⌝ -∗ ∃ sz : Bool,
        AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir γ.inc d ∗ ⌜d.sized = sz⌝ }> @ WalFs.walAuMask, ∅
          <{ WalFs.walDiskAtI a.dir γ.inc
              { d with H := d.H ++ [(WalOpG.save (catchUpHS hs ci ciTerm rt) ([] : List EntryM)).toRaw] },
            COMM Qsv (catchUpHS hs ci ciTerm rt) d }>) ∧
     (⌜¬ catchUpInLog so ents ci ciTerm⌝ -∗ ⌜uint.nat ci < 2 ^ 64 - 1⌝ ∗
        ∃ (kb : mvcc.KBReal) (Wb Pk : IProp GF) (bk : GMap GoString backend.BktData),
        ⌜be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #kb.be ∧
          membership.membersDecode bk ∧ (membership.membersOfBk bk).1 ≠ ∅ ∧ kb.P.has mvcc.membersBI ∧ kb.P.has mvcc.membersRemovedBI⌝ ∗
        backend.isBackend kb.γB kb.P Wb Pk kb.be ∗ backend.bkRPool kb.γB kb.P kb.be ∗ threadTok ∗
        backend.rbNoClaim kb.γB kb.P membership.memberBkts ∗ backend.rbOwnIn kb.γB membership.memberBkts bk ∗
        ∀ keys : List w64, ⌜(∀ k, k ∈ keys ↔ ((membership.membersOfBk bk).1 !! k).isSome) ∧ keys.Nodup⌝ -∗
          (∀ al : Bool, ⌜(walSrvMr.encSnap
            (SnapshotMetadataM.mk (ConfStateM.mk (keys.filter (fun k => !(membership.learnerOfBk bk k)))
              (keys.filter (membership.learnerOfBk bk)) [] [] false) ci ciTerm) al).length < 2 ^ 40⌝) ∗
          (∀ al : Bool, ∃ sz : Bool,
            AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir γ.inc d ∗ ⌜d.sized = sz⌝ }> @ WalFs.walAuMask, ∅
              <{ WalFs.walDiskAtI a.dir γ.inc { d with H := d.H ++ [WalOpG.snap
                  (SnapshotMetadataM.mk (ConfStateM.mk (keys.filter (fun k => !(membership.learnerOfBk bk k)))
                    (keys.filter (membership.learnerOfBk bk)) [] [] false) ci ciTerm) al] },
                COMM Qsn (SnapshotMetadataM.mk (ConfStateM.mk (keys.filter (fun k => !(membership.learnerOfBk bk k)))
                  (keys.filter (membership.learnerOfBk bk)) [] [] false) ci ciTerm) d }>) ∗
          (∀ d1 : WalDur, Qsn (SnapshotMetadataM.mk (ConfStateM.mk
              (keys.filter (fun k => !(membership.learnerOfBk bk k))) (keys.filter (membership.learnerOfBk bk)) [] []
              false) ci ciTerm) d1 -∗ ∃ sz : Bool,
            AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir γ.inc d ∗ ⌜d.sized = sz⌝ }> @ WalFs.walAuMask, ∅
              <{ WalFs.walDiskAtI a.dir γ.inc
                  { d with H := d.H ++ [(WalOpG.save (catchUpHS hs ci ciTerm rt) ([] : List EntryM)).toRaw] },
                COMM Qsv (catchUpHS hs ci ciTerm rt) d }>) ∗
          (∀ d2 : WalDur, Qsv (catchUpHS hs ci ciTerm rt) d2 -∗
            AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir γ.inc d }> @ WalFs.walAuMask, ∅
              <{ WalFs.walDiskAtI a.dir γ.inc d, COMM Qcl d }>) ∗
          (∀ (sp : Loc) (dq : DFrac) (sc : SnapC) (d3 : WalDur),
            ⌜sc.model = SnapshotM.mk [] (SnapshotMetadataM.mk (ConfStateM.mk
              (keys.filter (fun k => !(membership.learnerOfBk bk k))) (keys.filter (membership.learnerOfBk bk)) [] []
              false) ci ciTerm)⌝ -∗
            snapOptCC sp dq (some sc) -∗ Qcl d3 -∗ WalFs.walSyncedLb a.dir γ.inc d3.H.length -∗ WalFs.walUnlockedTok -∗
            Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half -∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half -∗
            WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r -∗
            backend.bkRPool kb.γB kb.P kb.be -∗ threadTok -∗ backend.rbOwnIn kb.γB membership.memberBkts bk -∗
            WP (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
              {{ v, ∃ (w' hp : Loc) (esl : GoSlice) (sp' mp : Loc),
                  ⌜v = PairV (PairV (PairV (PairV #w' #hp) #esl) #sp') #mp⌝ ∗ KB w' hp esl sp' mp }}))))

/-- **The graceful callers' pair fact**: a view whose every state, opened at `E`, has its index at most `c` gives
`readCIAU` whose result has its index at most `c`. -/
theorem readCIAU_of_le (E : CoPset) (View : MetaCI → IProp GF) (c : w64) :
    □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜uint.nat m.1 ≤ uint.nat c⌝ ∗ (View m ={E,⊤}=∗ True)) ⊢
      readCIAU E View (fun m => iprop(□ ⌜uint.nat m.1 ≤ uint.nat c⌝)) := by
  iintro #Hacc
  unfold readCIAU readAU
  ihave Hacc1 := Hacc
  imod Hacc1 with ⟨%m, Hv, %hm, Hcl⟩
  imodintro
  iexists m
  iframe Hv
  iintro Hv
  imod Hcl $$ Hv with -
  imodintro
  by_cases h0 : m.1 = W64 0
  · simp only [h0, ↓reduceIte]
    imodintro; ipureintro; simp
  · simp only [h0, ↓reduceIte]
    ihave Hacc2 := Hacc
    imod Hacc2 with ⟨%m', Hv', %-, Hcl'⟩
    imodintro
    iexists m'
    iframe Hv'
    iintro Hv'
    imod Hcl' $$ Hv' with -
    imodintro
    imodintro; ipureintro; exact hm

end defs

end EtcdGrove
end Perennial
