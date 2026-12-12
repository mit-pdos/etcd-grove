/-
**`walpb.Snapshot` owned** (2026-12-12, pbfrac; ledger 2026-12-12, "`wal.WAL.SaveSnapshot.spec` ... route O"):
the owned predicates of the registered instance `pbSnapC` (`PbOwned`, `PbOwned.lean`), so that a snapshot can
be marshalled (`proto.MarshalPbOwned`) without being frozen, and its `ConfState` written afterwards.

- `snapOwnP l c sc csc`: the snapshot owned field by field (as `walSnapRoC` at `1`), its hidden fields
  included, its size cache `sc`; its conf state, if any, **owned too** (`csOwnP`, raft's `PbCsOwn.lean`: its
  hidden fields included), its size cache `csc`. (etcdserverpb's owned messages keep their sub-messages
  frozen; this one does not, which is what a caller writing the conf state needs. The cached append reads
  the conf state's cache as its length prefix, so the owner keeps that cache itself rather than in the
  protobuf invariant `pbMsg`, whose cache a non-frozen level does not track.)
- `snapCachesFresh c sc csc`: both caches `cacheStore` of their levels' sizes (what an uncached
  `PbModelSize` leaves).
- `pbSnapO`: `ownC` any caches, `ownCFresh` fresh ones, `anyC` the struct in any state.

The laws `PbOwnedOk pbSnapC pbSnapO` asks: `snapOwnC_ownC` (the decoded object), `snapOwnP_any`,
`snapOwnP_levels` here; the method contracts in `PbSnapshotOwnedOk.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshot
public import Proof.go_etcd_io.raft.v3.PbCsOwn
public import Proof.google_golang_org.protobuf.proto.PbOwned

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.wal go_etcd_io.raft.v3 WalEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- An owned conf state pointer: nil, or an owned `*ConfState` (`csOwnP`) with size cache `sc`. -/
def walCsOwnOpt (p : Loc) : Option WalCsC → w32 → IProp GF
  | none, _ => iprop(⌜p = null⌝)
  | some w, sc => csOwnP p w.toCSC sc

/-- **A `*walpb.Snapshot` owned, holding exactly `c`, its size cache `sc`, its conf state's `csc`** (see the
file header). -/
def snapOwnP (l : Loc) (c : WalSnapC) (sc csc : w32) : IProp GF :=
  iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState) (pi pt pc : Loc) (us : GoSlice),
    ⌜l ≠ null⌝ ∗
    l.[walpb.Snapshot, go!"state"] ↦ st ∗
    l.[walpb.Snapshot, go!"Index"] ↦ pi ∗ recCell pi c.index ∗
    l.[walpb.Snapshot, go!"Term"] ↦ pt ∗ recCell pt c.term ∗
    l.[walpb.Snapshot, go!"ConfState"] ↦ pc ∗ walCsOwnOpt pc c.confState csc ∗
    l.[walpb.Snapshot, go!"unknownFields"] ↦ us ∗ us ↦* c.uf ∗
    l.[walpb.Snapshot, go!"sizeCache"] ↦ sc ∗
    ⌜ufWire walSnapSchema c.uf⌝)

/-- **Both caches fresh**: the snapshot's `cacheStore` of its size, its conf state's (if any) of its size. -/
def snapCachesFresh (c : WalSnapC) (sc csc : w32) : Prop :=
  sc = cacheStore (walSnapSize c) ∧ ∀ w, c.confState = some w → csc = cacheStore (csSize w.toCSC)

/-- An owned snapshot, any caches (`pbSnapO`'s `ownC`). -/
def snapOwnAny (l : Loc) (c : WalSnapC) : IProp GF := iprop(∃ sc csc, snapOwnP l c sc csc)

/-- An owned snapshot, its caches fresh (`pbSnapO`'s `ownCFresh`). -/
def snapOwnFresh (l : Loc) (c : WalSnapC) : IProp GF :=
  iprop(∃ sc csc, snapOwnP l c sc csc ∗ ⌜snapCachesFresh c sc csc⌝)

/-- A `*walpb.Snapshot` in any state (`pbSnapO`'s `anyC`). -/
def snapStructAny (l : Loc) : IProp GF := iprop(∃ v : walpb.Snapshot, l ↦ v)

/-- **`walpb.Snapshot`'s owned predicates** (see the file header). -/
def pbSnapO : PbOwned (pbSnapC (GF := GF)) where
  ownC := snapOwnAny
  ownCFresh := snapOwnFresh
  anyC := snapStructAny

@[simp] theorem pbSnapO_ownC : (pbSnapO (GF := GF)).ownC = snapOwnAny := rfl
@[simp] theorem pbSnapO_ownCFresh : (pbSnapO (GF := GF)).ownCFresh = snapOwnFresh := rfl
@[simp] theorem pbSnapO_anyC : (pbSnapO (GF := GF)).anyC = snapStructAny := rfl

/-! ## Laws -/

open Iris.ProofMode in
/-- **Folding an owned snapshot back from its fields.** -/
theorem snapOwnP_fold (l : Loc) (c : WalSnapC) (st : google_golang_org.protobuf.internal.impl.MessageState)
    (pi pt pc : Loc) (us : GoSlice) (sc csc : w32) (hl : l ≠ null) (hu : ufWire walSnapSchema c.uf) :
    (l.[walpb.Snapshot, go!"state"] ↦ st : IProp GF) -∗
    l.[walpb.Snapshot, go!"Index"] ↦ pi -∗ recCell pi c.index -∗
    l.[walpb.Snapshot, go!"Term"] ↦ pt -∗ recCell pt c.term -∗
    l.[walpb.Snapshot, go!"ConfState"] ↦ pc -∗ walCsOwnOpt pc c.confState csc -∗
    l.[walpb.Snapshot, go!"unknownFields"] ↦ us -∗ us ↦* c.uf -∗
    l.[walpb.Snapshot, go!"sizeCache"] ↦ sc -∗ snapOwnP l c sc csc := by
  iintro Hst HI HIc HT HTc HC Hc HU HUs Hsc
  unfold snapOwnP
  iexists st, pi, pt, pc, us
  iframe
  ipureintro; exact ⟨hl, hu⟩

open Iris.ProofMode in
/-- An owned snapshot is not nil. -/
theorem snapOwnP_ne (l : Loc) (c : WalSnapC) (sc csc : w32) :
    snapOwnP (GF := GF) l c sc csc ⊢ ⌜l ≠ null⌝ := by
  unfold snapOwnP
  iintro ⟨%st, %pi, %pt, %pc, %us, %H, -⟩
  ipureintro; exact H

open Iris.ProofMode in
/-- An owned conf state pointer's unknown fields are valid. -/
theorem walCsOwnOpt_uf (p : Loc) (o : Option WalCsC) (sc : w32) :
    walCsOwnOpt (GF := GF) p o sc ⊢ ⌜∀ w, o = some w → ufWire csSchema w.uf⌝ := by
  cases o with
  | none => unfold walCsOwnOpt; iintro -; ipureintro; intro w h; cases h
  | some w =>
    unfold walCsOwnOpt
    iintro H
    ihave %Hu := csOwnP_uf _ _ _ $$ H
    ipureintro; intro w' h; cases h; exact Hu

open Iris.ProofMode in
/-- **An owned snapshot's unknown fields are valid at both levels** (`ufValid`). -/
theorem snapOwnP_levels (l : Loc) (c : WalSnapC) (sc csc : w32) :
    snapOwnP (GF := GF) l c sc csc ⊢ ⌜∀ p ∈ c.levels, ufWire p.1 p.2⌝ := by
  unfold snapOwnP
  iintro ⟨%st, %pi, %pt, %pc, %us, -, -, -, -, -, -, -, Hc, -, -, -, %Hu⟩
  ihave %Hcu := walCsOwnOpt_uf _ _ _ $$ Hc
  ipureintro
  intro p hp
  rcases hc : c.confState with _ | w
  · simp only [WalSnapC.levels, hc, List.mem_singleton] at hp
    subst hp; exact Hu
  · simp only [WalSnapC.levels, hc, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Hu
    · exact Hcu w hc

theorem recCell_optCell {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc) (o : Option V) :
    recCell (GF := GF) p o = optCell p o := by
  cases o <;> rfl

open Iris.ProofMode in
/-- A decoded conf state pointer is an owned one. -/
theorem walCsOwnC_own (p : Loc) (o : Option WalCsC) :
    walCsOwnC (GF := GF) p o ⊢ ∃ sc, walCsOwnOpt p o sc := by
  cases o with
  | none =>
    unfold walCsOwnC walCsOwnOpt
    iintro %H; iexists W32 0; ipureintro; exact H
  | some w =>
    unfold walCsOwnC walCsOwnOpt
    iintro ⟨%v, Hl, Hv, HL, HO, HN, HA, HU, %Hu⟩
    iexists v.sizeCache'
    iapply csOwnP_of_struct p v w.toCSC
    rw [recCell_optCell]
    iframe
    ipureintro; exact Hu

open Iris.ProofMode in
/-- **The decoded snapshot is an owned one** (`PbOwnedOk`'s first law). -/
theorem snapOwnC_ownAny (l : Loc) (c : WalSnapC) :
    snapOwnC (GF := GF) l c ⊢ snapOwnAny l c := by
  unfold snapOwnC snapOwnAny snapOwnP
  iintro ⟨%v, Hl, HI, HT, HC, HU, %Hu⟩
  ihave %Hn := typedPointsto_not_null _ _ _ $$ Hl
  ihave ⟨%csc, HC⟩ := walCsOwnC_own _ _ $$ HC
  rcases v with ⟨st, pi, pt, pc, us, sc⟩
  iStructNamed Hl
  iexists sc, csc, st, pi, pt, pc, us
  iframe
  ipureintro; exact ⟨Hn, Hu⟩

open Iris.ProofMode in
/-- An owned snapshot is a snapshot in some state. -/
theorem snapOwnP_any (l : Loc) (c : WalSnapC) (sc csc : w32) :
    snapOwnP (GF := GF) l c sc csc ⊢ snapStructAny l := by
  unfold snapOwnP snapStructAny
  iintro ⟨%st, %pi, %pt, %pc, %us, %Hn, Hst, HI, -, HT, -, HC, -, HU, -, Hsc, -⟩
  iexists (walpb.Snapshot.mk st pi pt pc us sc)
  iapply typedPointsto_combine _ _ _ Hn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

open Iris.ProofMode in
/-- A cell pointer is nil iff the cell is unset. -/
theorem recCell_null {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc) (o : Option V) :
    recCell (GF := GF) p o ⊢ ⌜p = null ↔ o = none⌝ := by
  cases o with
  | none => unfold recCell; iintro %H; ipureintro; simp [H]
  | some v =>
    unfold recCell
    iintro H
    ihave %Hn := typedPointsto_not_null p _ _ $$ H
    ipureintro; simp [Hn]

/-- A conf state pointer is nil iff there is no conf state. -/
theorem walCsOwnOpt_null (p : Loc) (o : Option WalCsC) (sc : w32) :
    walCsOwnOpt (GF := GF) p o sc ⊢ ⌜p = null ↔ o = none⌝ := by
  cases o with
  | none => unfold walCsOwnOpt; iintro %H; ipureintro; simp [H]
  | some w =>
    unfold walCsOwnOpt
    iintro H
    ihave %Hn := csOwnP_ne _ _ _ $$ H
    ipureintro; simp [Hn]

/-! ## The WAL's owned snapshot -/

/-- **`sp` points to an owned `walpb.Snapshot` of metadata `md`, with `Index` and `Term` set, whose conf state
is non-nil iff `cs` and whose encoding is `Mr.encSnap md al`**: `walSnapAt`'s owned form (`snapOwnAny`, any
caches; 2026-12-12, pbfrac, ledger 2026-12-12). -/
def walSnapOwnAt (Mr : WalMarshal) (sp : Loc) (md : SnapshotMetadataM) (al cs : Bool) : IProp GF :=
  iprop(∃ c : WalSnapC, snapOwnAny sp c ∗
    ⌜c.model = md ∧ c.index = some md.Index' ∧ c.term = some md.Term' ∧
      cs = c.confState.isSome ∧ snapEnc c = Mr.encSnap md al⌝)

/-! ## The conf state pointer pinned (2026-12-12, pinsnap; ledger 2026-12-12, "`wal.WAL.SaveSnapshot.specOwned` ...
G8")

`snapOwnP` hides the conf state's pointer `pc` under its existential, so a caller that built the snapshot over
its own `&cs` gets back `csOwnP pc'` for an unknown `pc'`. `snapOwnPin … pc` is `snapOwnP`'s body with `pc` a
parameter; the pinned predicates below are the primary form, the existential ones `∃ pc` of them
(`snapOwnP_pin`, `walSnapOwnAt_pin`). -/

/-- **A `*walpb.Snapshot` owned, holding exactly `c`, its conf state pointer `pc`** (`snapOwnP` with `pc`
pinned; nil iff there is no conf state). -/
def snapOwnPin (l : Loc) (c : WalSnapC) (sc csc : w32) (pc : Loc) : IProp GF :=
  iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState) (pi pt : Loc) (us : GoSlice),
    ⌜l ≠ null⌝ ∗
    l.[walpb.Snapshot, go!"state"] ↦ st ∗
    l.[walpb.Snapshot, go!"Index"] ↦ pi ∗ recCell pi c.index ∗
    l.[walpb.Snapshot, go!"Term"] ↦ pt ∗ recCell pt c.term ∗
    l.[walpb.Snapshot, go!"ConfState"] ↦ pc ∗ walCsOwnOpt pc c.confState csc ∗
    l.[walpb.Snapshot, go!"unknownFields"] ↦ us ∗ us ↦* c.uf ∗
    l.[walpb.Snapshot, go!"sizeCache"] ↦ sc ∗
    ⌜ufWire walSnapSchema c.uf⌝)

open Iris.ProofMode in
/-- **Folding a pinned owned snapshot back from its fields.** -/
theorem snapOwnPin_fold (l : Loc) (c : WalSnapC) (st : google_golang_org.protobuf.internal.impl.MessageState)
    (pi pt pc : Loc) (us : GoSlice) (sc csc : w32) (hl : l ≠ null) (hu : ufWire walSnapSchema c.uf) :
    (l.[walpb.Snapshot, go!"state"] ↦ st : IProp GF) -∗
    l.[walpb.Snapshot, go!"Index"] ↦ pi -∗ recCell pi c.index -∗
    l.[walpb.Snapshot, go!"Term"] ↦ pt -∗ recCell pt c.term -∗
    l.[walpb.Snapshot, go!"ConfState"] ↦ pc -∗ walCsOwnOpt pc c.confState csc -∗
    l.[walpb.Snapshot, go!"unknownFields"] ↦ us -∗ us ↦* c.uf -∗
    l.[walpb.Snapshot, go!"sizeCache"] ↦ sc -∗ snapOwnPin l c sc csc pc := by
  iintro Hst HI HIc HT HTc HC Hc HU HUs Hsc
  unfold snapOwnPin
  iexists st, pi, pt, us
  iframe
  ipureintro; exact ⟨hl, hu⟩

open Iris.ProofMode in
/-- **`snapOwnP` is `snapOwnPin` at some conf state pointer.** -/
theorem snapOwnP_pin (l : Loc) (c : WalSnapC) (sc csc : w32) :
    snapOwnP (GF := GF) l c sc csc ⊣⊢ ∃ pc, snapOwnPin l c sc csc pc := by
  constructor
  · unfold snapOwnP snapOwnPin
    iintro ⟨%st, %pi, %pt, %pc, %us, H⟩
    iexists pc, st, pi, pt, us
    iexact H
  · unfold snapOwnP snapOwnPin
    iintro ⟨%pc, %st, %pi, %pt, %us, H⟩
    iexists st, pi, pt, pc, us
    iexact H

open Iris.ProofMode in
/-- A pinned owned snapshot is an owned one. -/
theorem snapOwnPin_own (l : Loc) (c : WalSnapC) (sc csc : w32) (pc : Loc) :
    snapOwnPin (GF := GF) l c sc csc pc ⊢ snapOwnP l c sc csc := by
  iintro H
  iapply (snapOwnP_pin l c sc csc).2
  iexists pc
  iexact H

open Iris.ProofMode in
/-- A pinned owned snapshot is not nil. -/
theorem snapOwnPin_ne (l : Loc) (c : WalSnapC) (sc csc : w32) (pc : Loc) :
    snapOwnPin (GF := GF) l c sc csc pc ⊢ ⌜l ≠ null⌝ := by
  unfold snapOwnPin
  iintro ⟨%st, %pi, %pt, %us, %H, -⟩
  ipureintro; exact H

/-- An owned snapshot, its conf state at `pc`, any caches (`pbSnapOAt pc`'s `ownC`). -/
def snapOwnAnyAt (pc l : Loc) (c : WalSnapC) : IProp GF := iprop(∃ sc csc, snapOwnPin l c sc csc pc)

/-- An owned snapshot, its conf state at `pc`, its caches fresh (`pbSnapOAt pc`'s `ownCFresh`). -/
def snapOwnFreshAt (pc l : Loc) (c : WalSnapC) : IProp GF :=
  iprop(∃ sc csc, snapOwnPin l c sc csc pc ∗ ⌜snapCachesFresh c sc csc⌝)

/-- **`walpb.Snapshot`'s owned predicates, the conf state at `pc`.** Not a `PbOwnedOk` instance (a decoded
snapshot's conf state pointer is arbitrary, so `PbOwnedOk`'s first law fails); it meets `PbOwnedMarshalOk`,
what marshalling needs (`PbSnapshotOwnedOk.lean`). -/
def pbSnapOAt (pc : Loc) : PbOwned (pbSnapC (GF := GF)) where
  ownC := snapOwnAnyAt pc
  ownCFresh := snapOwnFreshAt pc
  anyC := snapStructAny

@[simp] theorem pbSnapOAt_ownC (pc : Loc) : (pbSnapOAt (GF := GF) pc).ownC = snapOwnAnyAt pc := rfl
@[simp] theorem pbSnapOAt_ownCFresh (pc : Loc) :
    (pbSnapOAt (GF := GF) pc).ownCFresh = snapOwnFreshAt pc := rfl
@[simp] theorem pbSnapOAt_anyC (pc : Loc) : (pbSnapOAt (GF := GF) pc).anyC = snapStructAny := rfl

/-- **`walSnapOwnAt` with the conf state pointer pinned at `pc`** (`pc` first: `walSnapOwnAtP Mr pc` is a
snapshot predicate `Sv` of `SaveSnapshot.specS`). After the call, the caller unfolds it to
`sp.ConfState ↦ pc ∗ csOwnP pc w.toCSC csc` (`c.confState = some w`, `c.model = md`). -/
def walSnapOwnAtP (Mr : WalMarshal) (pc sp : Loc) (md : SnapshotMetadataM) (al cs : Bool) : IProp GF :=
  iprop(∃ c : WalSnapC, snapOwnAnyAt pc sp c ∗
    ⌜c.model = md ∧ c.index = some md.Index' ∧ c.term = some md.Term' ∧
      cs = c.confState.isSome ∧ snapEnc c = Mr.encSnap md al⌝)

open Iris.ProofMode in
/-- **`snapOwnAny` is `snapOwnAnyAt` at some conf state pointer.** -/
theorem snapOwnAny_pin (l : Loc) (c : WalSnapC) :
    snapOwnAny (GF := GF) l c ⊣⊢ ∃ pc, snapOwnAnyAt pc l c := by
  constructor
  · unfold snapOwnAny snapOwnAnyAt
    iintro ⟨%sc, %csc, H⟩
    ihave ⟨%pc, H⟩ := (snapOwnP_pin l c sc csc).1 $$ H
    iexists pc, sc, csc
    iexact H
  · unfold snapOwnAny snapOwnAnyAt
    iintro ⟨%pc, %sc, %csc, H⟩
    iexists sc, csc
    iapply (snapOwnP_pin l c sc csc).2
    iexists pc
    iexact H

open Iris.ProofMode in
/-- **`walSnapOwnAt` is `walSnapOwnAtP` at some conf state pointer.** -/
theorem walSnapOwnAt_pin (Mr : WalMarshal) (sp : Loc) (md : SnapshotMetadataM) (al cs : Bool) :
    walSnapOwnAt (GF := GF) Mr sp md al cs ⊣⊢ ∃ pc, walSnapOwnAtP Mr pc sp md al cs := by
  constructor
  · unfold walSnapOwnAt walSnapOwnAtP
    iintro ⟨%c, H, %Hc⟩
    ihave ⟨%pc, H⟩ := (snapOwnAny_pin sp c).1 $$ H
    iexists pc, c
    iframe H
    ipureintro; exact Hc
  · unfold walSnapOwnAt walSnapOwnAtP
    iintro ⟨%pc, %c, H, %Hc⟩
    iexists c
    isplitl
    · iapply (snapOwnAny_pin sp c).2
      iexists pc
      iexact H
    ipureintro; exact Hc

end defs

end EtcdGrove
end Perennial
