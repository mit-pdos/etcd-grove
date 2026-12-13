/-
The lessor's backend, as the lessor's writes use it (2026-10-13, unit 9). Lean-first (no Rocq
counterpart).

`Lease.persistTo(b)` (`Grant`, `Checkpoint`) takes the backend's batch lock inside the apply
(`tx.LockInsideApply()`), writes the lease's record into the `Lease` bucket
(`schema.MustUnsafePutLease`: one `tx.UnsafePut(Lease, ...)`) and unlocks. `leaseBackend b P f`
is that much of the backend `b` (an interface the lessor holds): `BatchTx()` returns a batch
transaction whose `LockInsideApply()`, under the batch lock's critical-section contract
`srvApi.csContractA P g Pre Q Post` (the lock's invariant `P`, the post-lock hook `g`, of value `f`: the apply
package's environment), for a write-back token `T` and a lent open share `R` of the backend
(2026-10-17, unit N4, D14f: the real backend's `Unlock` spends a write-back, its `LockInsideApply`
needs the backend open), gives a token `Lk (Post ∗ R)` that `UnsafePut` into the `Lease` bucket
keeps and `Unlock()` turns into `Post ∗ R`. The put takes the right `Rb r` to write the tracked
buckets `r` (the real backend's client half of them, `backend.rbOwn`: the bucket is tracked, D22)
and gives back `Rb (mvcc.rbSet r "lease" k v)` (leases T3, L3c, 2026-10-27: until then the put had
no effect a caller could see; `Rb` defaults to no right and no effect). A contract on the lessor's environment (as mvcc's `isKeyBackend`
was for the store before `BackendBridge.lean`): not yet proved of the real backend.

`lessorBackend lp P f`: the lessor's `b` is such a backend (`newLessor` sets it; `Recover`,
names-only, replaces it under the lessor's lock: D22 receiver epochs, S7c, the field half the
lock's, half its user's, `lessorBeOn`, which the lent part `Ln` lends: the lease-grant stage, 2.12,
2026-11-02; until then the write token).

`lessorExpiredC lp GA`: the lessor's `expiredC` (read-only), the channel `ExpiredLeasesC`
returns, of slices of leases each of which met the lessor's grant guard `GA` (D19n, 2026-10-18:
the expiry loop sends only non-empty slices of leases of its map; until then no logical content;
the lease-expiry plan's X3, 2026-11-04: the slice and each lease's `ID` read-only, `expiredLeases`);
a server whose guard is `False` receives nothing from it. (The lease-grant plan, 2026-11-02, D1)
A slice is sent only once a lease has expired, so each also refutes the deployment premise
`leasesNoExpiry` (no lease granted in the run expires before the run ends): a server whose guard
implies that premise receives nothing either.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Perennial.Golang.Theory.Chan.Idioms.Bag
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseRecord
public import Proof.go_etcd_io.etcd.server.v3.lease.MvccShapes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Iris.BI Iris.ProofMode

-- `leasesNoExpiry`: `LessorTime.lean` (moved 2026-12-08, lease timing stage B: the seals of `lessorTimeInv` record its negation).

-- `Mode`: `InvLessor.lean` (moved 2026-11-04, X7 option (iii): `KVNames` and `AEnv` name it).

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The batch transaction `tx`** as the lessor's writes use it (persistent): `LockInsideApply()`
under the critical-section contract (over mvcc's API's `hookRun`, `csContractA`, at the hook `g`
whose value `f` is: strict M1, 2026-11-05, so that a `nil` hook is the caller's view shift) gives the lock's token `Lk false Post`; `UnsafePut` into the
`Lease` bucket (the value of `schema.Lease`) of an 8-byte key (a lease's id: unit N4, 2026-10-17;
an empty key is fatal in the real backend) takes the token of a session with no put yet (`Lk false`)
and gives the token of one with its put (`Lk true`), putting the entry into the tracked buckets
`Rb` holds (L3c); `Unlock()` takes either and gives `Post`. (prove-ps2-newlessor5, 2026-11-21: one
put per lock, which is all the lessor does, `persistTo`'s one `MustUnsafePutLease`; until then any
number of puts at no cost, which the real backend does not meet, its `UnsafePut` counting a pending
operation each, `pend + 1 < 2 ^ 58`.) -/
def leaseBatchTx (tx : GoInterfaceOk) (P : IProp GF) (f : val) (T R : IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (RbP : GMap GoString backend.BktData → GoString → GoString → IProp GF := fun _ _ _ => iprop(True))
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(∃ Lk : Bool → IProp GF → IProp GF,
    □ (∀ (g : GoFunc) (Pre Q Post : IProp GF), ⌜f = #g⌝ →
      {{ srvApi.csContractA P g Pre Q Post BL ∗ T ∗ R }}
        (App (Val #(methods tx.ty go!"LockInsideApply" tx.v)) (Val #()))
      {{ RET #(); Lk false iprop(Post ∗ R) }}) ∗
    □ (∀ (R : IProp GF) (bk : GoInterface) (key val : GoSlice) (kb vb : GoString)
        (r : GMap GoString backend.BktData),
      {{ ⌜kb.length = 8⌝ ∗ Lk false R ∗ globalAddr go_etcd_io.etcd.server.v3.storage.schema.Lease ↦□ bk ∗
          key ↦*□ kb ∗ val ↦*□ vb ∗ Rb r ∗ RbP r kb vb }}
        (App (App (App (Val #(methods tx.ty go!"UnsafePut" tx.v)) (Val #bk)) (Val #key))
          (Val #val))
      {{ RET #(); Lk true R ∗ Rb (mvcc.rbSet r mvcc.leaseName kb vb) }}) ∗
    □ (∀ (b : Bool) (R : IProp GF),
      {{ Lk b R }} (App (Val #(methods tx.ty go!"Unlock" tx.v)) (Val #())) {{ RET #(); R }}))

instance leaseBatchTx_persistent (tx : GoInterfaceOk) (P : IProp GF) (f : val) (T R : IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF)
    (RbP : GMap GoString backend.BktData → GoString → GoString → IProp GF) (BL : Loc → backend.RView → IProp GF) :
    Persistent (leaseBatchTx tx P f T R Rb RbP BL) := by
  unfold leaseBatchTx; infer_instance

/-- **The backend `b`** as the lessor uses it (persistent): the `Lease` bucket variable of
`schema` holds a fixed value, and `BatchTx()` returns a `leaseBatchTx`. -/
def leaseBackend (b : GoInterface) (P : IProp GF) (f : val) (T R : IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (RbP : GMap GoString backend.BktData → GoString → GoString → IProp GF := fun _ _ _ => iprop(True))
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop((∃ bk : GoInterface, globalAddr go_etcd_io.etcd.server.v3.storage.schema.Lease ↦□ bk) ∗
    ∃ bi : GoInterfaceOk, ⌜b = GoInterface.ok bi⌝ ∗
    □ ({{ True }} (App (Val #(methods bi.ty go!"BatchTx" bi.v)) (Val #()))
      {{ (tx : GoInterfaceOk), RET #(GoInterface.ok tx); leaseBatchTx tx P f T R Rb RbP BL }}))

instance leaseBackend_persistent (b : GoInterface) (P : IProp GF) (f : val) (T R : IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF)
    (RbP : GMap GoString backend.BktData → GoString → GoString → IProp GF) (BL : Loc → backend.RView → IProp GF) :
    Persistent (leaseBackend b P f T R Rb RbP BL) := by
  unfold leaseBackend; infer_instance

/-- **The lessor's backend** (persistent): a `leaseBackend` `b`, and the lent part `Ln` lends a
fraction of the lessor's `b` field at `b` (D22 receiver epochs, S7c, 2026-10-23: the field is no
longer read-only, `Recover` replaces it; until then `lF "b" lp ↦□ b`, which that store refutes):
the writes read `le.b` under the lessor's lock, holding it. (The lease-grant stage, 2.12,
2026-11-02) The lent part is apart from the write token `T`, which the write spends: `Grant` and
`Checkpoint` give `Ln` back; until then the token lent the field and was spent with it.) (The
mvcc merge, 2026-11-06: this branch's coordinator had fixed the same give-back by a lens in the lent
open share `R`; `lean`'s `Ln` kept, the server on `lean` being written against it.) -/
def lessorBackend (lp : Loc) (P : IProp GF) (f : val) (T Ln R : IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (RbP : GMap GoString backend.BktData → GoString → GoString → IProp GF := fun _ _ _ => iprop(True))
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(∃ b : GoInterface, leaseBackend b P f T R Rb RbP BL ∗
    □ (Ln -∗ ∃ dq : DFrac, lF go!"b" lp ↦{dq} b ∗ (lF go!"b" lp ↦{dq} b -∗ Ln)))

instance lessorBackend_persistent (lp : Loc) (P : IProp GF) (f : val) (T Ln R : IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF)
    (RbP : GMap GoString backend.BktData → GoString → GoString → IProp GF) (BL : Loc → backend.RView → IProp GF) :
    Persistent (lessorBackend lp P f T Ln R Rb RbP BL) := by
  unfold lessorBackend; infer_instance

/-- **A weaker put right** (D11 (b) slice 4, 2026-12-12): a lessor backend whose put takes `RbP` is
one whose put takes any `RbP'` that gives `RbP`; at `RbP' := True`, a backend whose put right the
caller always has. -/
theorem lessorBackend_RbP_mono (lp : Loc) (P : IProp GF) (f : val) (T Ln R : IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF)
    (RbP RbP' : GMap GoString backend.BktData → GoString → GoString → IProp GF)
    {BL : Loc → backend.RView → IProp GF} :
    lessorBackend lp P f T Ln R Rb RbP BL ∗ □ (∀ r kb vb, RbP' r kb vb -∗ RbP r kb vb) ⊢
      lessorBackend lp P f T Ln R Rb RbP' BL := by
  iintro ⟨Hb, #Hw⟩
  iunfold lessorBackend at Hb
  icases Hb with ⟨%b, #Hlb, #Hln⟩
  iunfold lessorBackend
  iexists b
  isplitl []
  · iunfold leaseBackend at Hlb
    icases Hlb with ⟨#Hbk, %bi, %Hbi, #HBT⟩
    iunfold leaseBackend
    iframe Hbk
    iexists bi
    isplitr
    · ipureintro; exact Hbi
    iintro !> %Φ !> - HΦ
    iapply HBT $$ [] 
    · itrivial
    iintro !> %tx #Htx
    iapply HΦ
    iunfold leaseBatchTx at Htx
    icases Htx with ⟨%Lk, #HL, #HP, #HU⟩
    iunfold leaseBatchTx
    iexists Lk
    iframe HL HU
    iintro !> %R' %bk %key %val %kb %vb %r %Φ' !> ⟨%Hkl, HLk, #Hbk', #Hk, #Hv, HRb, HRbP⟩ HΦ'
    iapply HP $$ [HLk HRb HRbP] HΦ'
    iframe HLk Hbk' Hk Hv HRb
    isplitr
    · ipureintro; exact Hkl
    iapply Hw $$ HRbP
  · iexact Hln

/-- (D67 step 3b) **A lessor backend that lends a read is one at the default** (`BL := True`): a contract at the
default lends any read (`srvApi.csContractA_lend`). For a caller whose hook does not read (mvccfull's writer). -/
theorem lessorBackend_unlend (lp : Loc) (P : IProp GF) (f : val) (T Ln R : IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF)
    (RbP : GMap GoString backend.BktData → GoString → GoString → IProp GF)
    (BL : Loc → backend.RView → IProp GF) :
    lessorBackend lp P f T Ln R Rb RbP BL ⊢ lessorBackend lp P f T Ln R Rb RbP := by
  iintro Hb
  iunfold lessorBackend at Hb
  icases Hb with ⟨%b, #Hlb, #Hln⟩
  iunfold lessorBackend
  iexists b
  isplitl []
  · iunfold leaseBackend at Hlb
    icases Hlb with ⟨#Hbk, %bi, %Hbi, #HBT⟩
    iunfold leaseBackend
    iframe Hbk
    iexists bi
    isplitr
    · ipureintro; exact Hbi
    iintro !> %Φ !> - HΦ
    iapply HBT $$ []
    · itrivial
    iintro !> %tx #Htx
    iapply HΦ
    iunfold leaseBatchTx at Htx
    icases Htx with ⟨%Lk, #HL, #HP, #HU⟩
    iunfold leaseBatchTx
    iexists Lk
    iframe HP HU
    iintro !> %g %Pre %Q %Post %Hfg %Φ' !> ⟨Hcs, HT, HR⟩ HΦ'
    ihave Hcs := srvApi.csContractA_lend P g Pre Q Post BL $$ Hcs
    iapply HL $$ %g %Pre %Q %Post %Hfg [Hcs HT HR] HΦ'
    iframe
  · iexact Hln

/-- **The lessor `lp` is on the backend at `be`** (D22 receiver epochs, S7c, 2026-10-23; not
persistent): its user's half of `le.b` (the other half is the lessor's lock's, `lessorExtra`), the
backend's `*backend` at `be`. The writes' contract (`NewLessor`'s) takes it in their write right,
so that it names the backend they write to; `Recover` replaces both halves under the lock. -/
def lessorBeOn (lp be : Loc) : IProp GF :=
  iprop(lF go!"b" lp ↦{DFrac.own (1 : Qp).half}
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
      #be : GoInterface))

/-- (the lease-expiry plan's X3, 2026-11-04) **A slice of expired leases `ls`**, as the lessor's
expiry loop sends it on `expiredC` (`revokeExpiredLeases`, `lessor.go:640-660` at the etcd pin):
read-only, its elements `ps` non-empty (`if len(ls) != 0`), each a non-null `*Lease` of the lessor's
map whose `ID` (never written after `NewLease`) is read-only at `id`, with the grant guard `GA id`
(every lease of the map was granted under it, `lessorAuth`'s `leaseGranted`). What the server's
`revokeExpiredLeases` reads (`curLease.ID`). -/
def expiredLeases (GA : w64 → IProp GF) (ls : GoSlice) : IProp GF :=
  iprop(∃ ps : List Loc, ⌜ps ≠ []⌝ ∗ ls ↦*□ ps ∗
    [∗list] p ∈ ps, ⌜p ≠ null⌝ ∗ ∃ id : w64, lsF go!"ID" p ↦□ id ∗ GA id)

instance expiredLeases_persistent (GA : w64 → IProp GF) [∀ id, Persistent (GA id)] (ls : GoSlice) :
    Persistent (expiredLeases GA ls) := by
  unfold expiredLeases; infer_instance

/-- **What a reader of an expired slice reads** (revoke-open review round 1, S1, 2026-11-06; the
server's `revokeExpiredLeases`): the slice's elements, read-only, each a non-null lease with its `ID`
read-only. -/
theorem expiredLeases_read (GA : w64 → IProp GF) (ls : GoSlice) :
    expiredLeases GA ls ⊢
      ∃ ps : List Loc, ls ↦*□ ps ∗ [∗list] p ∈ ps, ⌜p ≠ null⌝ ∗ ∃ id : w64, lsF go!"ID" p ↦□ id := by
  iintro H
  iunfold expiredLeases at H
  icases H with ⟨%ps, -, Hls, Hps⟩
  iexists ps
  iframe Hls
  iapply (BigSepL.bigSepL_mono_of_forall (fun {_ _} => by
    iintro ⟨%Hp, %id, Hid, -⟩
    isplitr
    · ipureintro; exact Hp
    iexists id; iexact Hid)) $$ Hps

/-- The lessor's `expiredC` (persistent): read-only, a channel of slices of leases each meeting the
grant guard `GA` (D19n; the lease-expiry plan's X3, 2026-11-04: the slice's elements, read-only,
with their `ID`s, `expiredLeases`; until then only "some lease of each meets `GA`"), (the lease-grant
plan's D1, 2026-11-02) each sent only once a lease has expired, so refuting `leasesNoExpiry`. -/
def lessorExpiredC (lp : Loc) (GA : w64 → IProp GF) : IProp GF :=
  iprop(∃ (c : GoChan) (γc : ChanNames), lF go!"expiredC" lp ↦□ c ∗
    isChanBag γc c (V := GoSlice) (fun ls => iprop(⌜¬ leasesNoExpiry⌝ ∗ expiredLeases GA ls)))

instance lessorExpiredC_persistent (lp : Loc) (GA : w64 → IProp GF) :
    Persistent (lessorExpiredC (GF := GF) lp GA) := by
  unfold lessorExpiredC; infer_instance

/-- **The right to stop the lessor `lp` once** (2026-11-04, R2b-3c part 2, the user's approval;
an opaque axiom until prove-ps2-lease, 2026-11-21): `NewLessor` gives it, `lessor.Stop` takes it.
Its `stopC` and `doneC` (read-only: `newLessor` sets them, `lessor.go:238-239`, nothing writes
them after) are channels on which nothing is ever sent, closed at most once: this right holds
`stopC`'s close token (`stopC` is a close-once channel, `onceRecv`, prove-ps2-renew, 2026-11-21:
`close(le.stopC)`, which a second call would make panic, is `Stop`'s alone; the expiry loop and
`Renew` only receive on it, through the lessor's `lessorStopRecv`; a broadcast channel's `.Pending`
until then, but `Renew` needs the receive side at any `hlc`, which `ownBroadcastChan` is not stated
at), and `doneC`'s receive side (a broadcast channel's `.Unknown`: `runLoop`'s deferred
`close(le.doneC)`, `lessor.go:621`, holds its close right). -/
def lessorStopTok (lp : Loc) : IProp GF :=
  iprop(∃ (c d : GoChan) (γt : GName) (γd : ChanNames), lF go!"stopC" lp ↦□ c ∗ lF go!"doneC" lp ↦□ d ∗
    onceRecv c γt ∗ token γt ∗ ownBroadcastChan d γd iprop(True) .Unknown)

end defs

section ttl
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- **A lease granted asked for a positive TTL has a positive TTL in the history** (the lease-expiry
plan's R5, 2026-11-04): from `lessor.Grant`'s success (`leaseLiveFrom`, its `ttl` field at
`grantTTL`). -/
theorem leaseGrant_ttl (γl : GName) (m : Nat) (id : w64) (l : Loc) (mt ttl : w64) (E : CoPset)
    (hE : ↑lessorRdN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ leaseLiveFrom γl m id l ∗ lsF go!"ttl" l ↦□ grantTTL mt ttl ⊢
      |={E}=> ∃ (i : Nat) (t : w64), ⌜m ≤ i ∧ sint.Z ttl ≤ sint.Z t⌝ ∗ leaseTTLAt γl i id t := by
  iintro H
  imod leaseLiveFrom_ttl γl m id l _ E hE $$ H with ⟨%i, %hi, #Ht⟩
  imodintro
  iexists i, grantTTL mt ttl
  iframe Ht
  ipureintro; exact ⟨hi, grantTTL_ge mt ttl⟩

end ttl

end lease
end EtcdGrove
end Perennial
