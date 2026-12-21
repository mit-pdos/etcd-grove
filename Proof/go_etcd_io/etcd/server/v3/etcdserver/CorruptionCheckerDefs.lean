/-
**The corruption checker's vocabulary** (#99, 2026-12-19): what `corruptionChecker`'s methods
(`corrupt.go`: `InitialCheck`, `PeriodicCheck`, `CompactHashCheck`, `checkPeerHashes`,
`handleConsistentHash`, `uncheckedRevisions`) need of their `Hasher` and of the checker itself.
Lean-first (no Rocq counterpart). No trusted text: definitions only.

The checker reaches the hash storage, the peers and the read barrier only through its `hasher`
(an interface value; in etcd a `hasherAdapter{s, storage}`). Its contract is split by the methods
each check calls (`InitialCheck` runs at boot, before the read loop exists, so it is given no read
contract), and is written over a vocabulary `CheckerVocab` the caller chooses:

* `H r c x`: a hash answer at revision `r` with compaction revision `c` is `x`. The cluster's choice is
  `CorruptionCheck.hashAnswerOk γ γk` (`MaintHashAgree.lean`), whose agreement law is
  `maintHashAgree_holds`;
* `Seen hdr c`: some member reported its current revision `hdr` and its compaction revision `c` from a
  committed state (`peer_bounds_join`'s conclusion);
* `Floor hdr c`: the local applied state covers such a report (`appliedPrefixLb` of a prefix bounding
  both, `peer_bounds_after_read`);
* `PErr err`: what a failed peer request's error is (for `InitialCheck`'s `errors.Is`; fixed by the
  peer client's spec, `getPeerHashKVs`);
* `Tok`: the checker goroutine's resources (reader slots of the hash storage and of the read loop,
  thread tokens), taken and given back by every hasher call.

**No alarm.** The contract has no clause for `TriggerCorruptAlarm`, and it carries the agreement law of
`H` (`hasherHashOk`): a proof of a check over it can call `TriggerCorruptAlarm` on no path, so a spec
proved over it says the check raises no `CORRUPT` alarm. Every alarm arm is excluded by one of two
facts: two answers `H r c x`, `H r c y` agree (the local recheck, the same-compaction peer
comparison, a second key of `hash2members`, `InitialCheck`'s mismatch), or a peer's reported revisions
are bounded by the local state after the read barrier (`PeriodicCheck`'s first two peer arms).

**Revision 0** (`hasherHashOk`, `HashByRev(0)`): `err = nil`, the hash is of the current revision
`cur ≥ 1`, at the current compaction revision. This is mvcc's `hashAnswerAt.zero` (codex-1,
`codex1-mvcc5b` `a91f4de482b`, `HashAnswer.lean`), which holds only with the fork fix `9e431751e`
(`HashByRev(0)` never returns a stored hash: `issues/etcd-mvcc-hashbyrev-zero-stored.md`; without it, a
stored hash of revision `0` is returned and the peers are asked at revision `0`). **Not yet pinned.**
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace CorruptionCheck

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The checker's vocabulary** (see the file header). -/
structure CheckerVocab (GF : BundledGFunctors) where
  /-- A hash answer: at revision `r` with compaction revision `c`, the hash `x`. -/
  H : w64 → w64 → w32 → IProp GF
  /-- A member reported current revision `hdr` and compaction revision `c` of a committed state. -/
  Seen : w64 → w64 → IProp GF
  /-- The local applied state covers a report `Seen hdr c`. -/
  Floor : w64 → w64 → IProp GF
  /-- A failed peer request's error. -/
  PErr : GoInterface → IProp GF
  /-- The checker goroutine's resources for its hasher calls. -/
  Tok : IProp GF

/-- The hash answers of `V` agree (`maintHashAgree`'s law, restated: `MaintWire.lean` is the dist
example's). -/
def hashAgree (V : CheckerVocab GF) : IProp GF :=
  iprop(□ ∀ r c x y, V.H r c x -∗ V.H r c y -∗ ⌜x = y⌝)

/-- **The hasher's local hash methods** (persistent), on the interface value `hz`: `MemberID`,
`ReqTimeout` return some value; `HashByRev(0)` (given the floors `obs` the read barrier gave) returns
`err = nil` and the hash of the current revision `cur ≥ 1` at the current compaction revision, which
bounds every floor; `Hashes()` returns a fresh slice whose entries are hash answers (a stored hash of
the compaction at `R`, `KeyValueHash{Revision: R, CompactRevision: prev}`, is the hash of the
committed log at `R` with compaction `prev`: mvcc's `storedFresh.law`); and the agreement law of `H`.
See the file header for revision `0`. -/
def hasherHashOk (V : CheckerVocab GF) (hz : GoInterface) : IProp GF :=
  iprop(hashAgree V ∗ ∃ (ty : go.GoType) (v : val), ⌜hz = interface.mkOk ty v⌝ ∗
    (□ ∀ Φ : val → IProp GF, (∀ id : w64, Φ #id) -∗
      WP (App (Val #(methods ty go!"MemberID" v)) (Val #())) {{ Φ }}) ∗
    (□ ∀ Φ : val → IProp GF, (∀ d : time.Duration, Φ #d) -∗
      WP (App (Val #(methods ty go!"ReqTimeout" v)) (Val #())) {{ Φ }}) ∗
    (□ ∀ (obs : List (w64 × w64)),
      {{ V.Tok ∗ [∗list] o ∈ obs, □ V.Floor o.1 o.2 }}
        (App (Val #(methods ty go!"HashByRev" v)) (Val #(W64 0)))
      {{ (h : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) (cur : w64) (err : GoInterface),
          RET (PairV (PairV #h #cur) #err);
          V.Tok ∗ ⌜err = GoInterface.nil⌝ ∗ ⌜h.Revision' = cur ∧ 1 ≤ sint.Z cur⌝ ∗
          □ V.H h.Revision' h.CompactRevision' h.Hash' ∗
          ⌜∀ o ∈ obs, sint.Z o.1 ≤ sint.Z cur ∧ sint.Z o.2 ≤ sint.Z h.CompactRevision'⌝ }}) ∗
    (□ {{ V.Tok }}
        (App (Val #(methods ty go!"Hashes" v)) (Val #()))
      {{ (sl : GoSlice), RET #sl; V.Tok ∗
          ∃ hs : List go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash, sl ↦* hs ∗
            [∗list] h ∈ hs, □ V.H h.Revision' h.CompactRevision' h.Hash' }}))

instance hasherHashOk_persistent (V : CheckerVocab GF) (hz : GoInterface) :
    Persistent (hasherHashOk V hz) := by
  unfold hasherHashOk hashAgree; infer_instance

/-- **A peer's answer** `p` (a `*peerHashKVResp`, read-only) to a hash request at revision `rev`:
with a response, its `Header` is not `nil` (the handler always sets it), the hash is an answer at
`rev` (the *requested* revision: the checker reads neither `HashRevision` nor checks it) with the
response's compaction revision, and the peer reported the header's revision with that compaction
revision; without one, an error of `PErr`. -/
def peerAnsOk (V : CheckerVocab GF) (rev : w64) (p : Loc) : IProp GF :=
  iprop(∃ pr : peerHashKVResp, p ↦□ pr ∗
    ((⌜pr.resp' = null⌝ ∗ □ V.PErr pr.err') ∨
     (∃ (rv : go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse)
        (hd : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader),
      ⌜pr.resp' ≠ null⌝ ∗ pr.resp' ↦□ rv ∗ ⌜rv.Header' ≠ null⌝ ∗ rv.Header' ↦□ hd ∗
      □ V.H rev rv.CompactRevision' rv.Hash' ∗ □ V.Seen hd.Revision' rv.CompactRevision')))

instance peerAnsOk_persistent (V : CheckerVocab GF) (rev : w64) (p : Loc) :
    Persistent (peerAnsOk V rev p) := by
  unfold peerAnsOk; infer_instance

/-- **The hasher's peer requests** (persistent): `PeerHashByRev(rev)`, at a positive `rev`, returns a
slice of answers (`peerAnsOk`). Only positive revisions: a peer asked at `0` answers at its own current
revision, which is not `rev`. -/
def hasherPeerOk (V : CheckerVocab GF) (hz : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜hz = interface.mkOk ty v⌝ ∗
    □ ∀ rev : w64, ⌜0 < sint.Z rev⌝ -∗
      {{ V.Tok }}
        (App (Val #(methods ty go!"PeerHashByRev" v)) (Val #rev))
      {{ (sl : GoSlice), RET #sl; V.Tok ∗
          ∃ ps : List Loc, sl ↦* ps ∗ [∗list] p ∈ ps, peerAnsOk V rev p }})

instance hasherPeerOk_persistent (V : CheckerVocab GF) (hz : GoInterface) :
    Persistent (hasherPeerOk V hz) := by
  unfold hasherPeerOk; infer_instance

/-- **The hasher's read barrier** (persistent): `LinearizableReadNotify(ctx)`, given the reports
`obs` received before it, returns some error, and when `nil` the local applied state covers each
report (`Floor`): every member's applied state when it answered is a committed prefix, and the read
index is at least every index committed before the read began. -/
def hasherReadOk (V : CheckerVocab GF) (hz : GoInterface) : IProp GF :=
  iprop(∃ (ty : go.GoType) (v : val), ⌜hz = interface.mkOk ty v⌝ ∗
    □ ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (obs : List (w64 × w64)),
      {{ V.Tok ∗ context.isContext ctx cd ∗ [∗list] o ∈ obs, □ V.Seen o.1 o.2 }}
        (App (Val #(methods ty go!"LinearizableReadNotify" v)) (Val #(GoInterface.ok ctx)))
      {{ (err : GoInterface), RET #err; V.Tok ∗
          (⌜err = GoInterface.nil⌝ -∗ [∗list] o ∈ obs, □ V.Floor o.1 o.2) }})

instance hasherReadOk_persistent (V : CheckerVocab GF) (hz : GoInterface) :
    Persistent (hasherReadOk V hz) := by
  unfold hasherReadOk; infer_instance

/-- **What `cm.mux` guards**: `latestRevisionChecked`, never negative (it starts at `0` and only
grows, `handleConsistentHash`). So `uncheckedRevisions` returns only hashes of positive revisions, the
peers are asked at positive revisions (`hasherPeerOk`), and the stored hash of a compaction at revision
`0` is never checked. -/
def latestP (cm : Loc) (q : Qp) : IProp GF :=
  iprop(∃ v : w64, (structFieldRef corruptionChecker go!"latestRevisionChecked" cm) ↦{DFrac.own q} v ∗ ⌜0 ≤ sint.Z v⌝)

/-- `latestP` is fractional (for `sync.init_RWMutex`): the parts' values agree. -/
instance latestP_fractional (cm : Loc) : Fractional (latestP (GF := GF) cm) where
  fractional p q := by
    have hpt : ∀ (v : w64),
        ((structFieldRef corruptionChecker go!"latestRevisionChecked" cm) ↦{DFrac.own (p + q)} v :
          IProp GF) ⊣⊢
        (structFieldRef corruptionChecker go!"latestRevisionChecked" cm) ↦{DFrac.own p} v ∗
          (structFieldRef corruptionChecker go!"latestRevisionChecked" cm) ↦{DFrac.own q} v :=
      fun v => (fractional_of_dfractional (fun dq => typedPointsto (GF := GF)
        (structFieldRef corruptionChecker go!"latestRevisionChecked" cm) v dq)).fractional p q
    unfold latestP
    constructor
    · iintro ⟨%v, Hp, %hv⟩
      icases (hpt v).1 $$ Hp with ⟨H1, H2⟩
      isplitl [H1]
      · iexists v; iframe H1; ipureintro; exact hv
      · iexists v; iframe H2; ipureintro; exact hv
    · iintro ⟨⟨%v, H1, %hv⟩, ⟨%v', H2, -⟩⟩
      icombine H1 H2 gives %Hag
      subst Hag
      iexists v
      isplitl [H1 H2]
      · iapply (hpt v).2; iframe H1 H2
      ipureintro; exact hv

/-- **A corruption checker `cm` of hasher `hz`** (persistent): its logger and hasher (read-only),
and the guard of its `mux` over `latestP`. A writer (`handleConsistentHash`) needs only the guard; a
reader (`uncheckedRevisions`) a reader token, `sync.ownRWMutex cm.mux (latestP cm)`. -/
def checkerOk (cm : Loc) (hz : GoInterface) : IProp GF :=
  iprop(∃ lg : Loc, (structFieldRef corruptionChecker go!"lg" cm) ↦□ lg ∗ zapLoggerOk lg ∗
    (structFieldRef corruptionChecker go!"hasher" cm) ↦□ hz ∗
    sync.isRWMutexGuard ((structFieldRef corruptionChecker go!"mux" cm)) (latestP cm))

instance checkerOk_persistent (cm : Loc) (hz : GoInterface) :
    Persistent (checkerOk (GF := GF) cm hz) := by
  unfold checkerOk; infer_instance

/-- A reader token of the checker's `mux` (`uncheckedRevisions`' `RLock`). -/
abbrev checkerReader (cm : Loc) : IProp GF :=
  sync.ownRWMutex ((structFieldRef corruptionChecker go!"mux" cm)) (latestP (GF := GF) cm)

end defs

end CorruptionCheck
end EtcdGrove
end Perennial

end
