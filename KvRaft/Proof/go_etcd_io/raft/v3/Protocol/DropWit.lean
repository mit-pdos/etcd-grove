-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/Protocol/DropWit.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# The drop witness's vocabulary (2026-12-01, #66 T3b; moved out of `EnterCutDrop.lean`)

`dropW` (a position the volatile log overwrote since the last cut, with a leader's log holding the
overwriting entry), `dropSnapCert`, `DropOk`, `firstPos`: helper c's definitions, here so that the
`RawNode`'s invariant (`rawDrop`, `InvRawnode.lean`) and the `Ready`'s hand-out (`lagWitD`) can name
them without importing the cut laws. And what the hand-out gives the node API's cut laws
(`lagWitD`): the batch's bounds (`DropBnds`) and, when the durable state holds the batch's first
entry or snapshot (`DropHeld`), the drop witness and the snapshot's certificate at the `Ready`'s term.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.GhostState

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section dropDefs
variable [GooseExts]

/-- A batch's first position: its snapshot's index, else its first entry's (`0` for an empty batch,
which no cut changes). -/
def firstPos (snap : Option SnapshotM) (es : List EntryM) : w64 :=
  match snap with
  | some sn => sn.Metadata'.Index'
  | none => match es.head? with
    | some e0 => e0.Index'
    | none => W64 0

/-- (2026-12-01, #66 T3b) **Where a batch may be cut with a drop witness**: `CutOkLe`'s bounds
without its "not held" clauses (the first entry above the base and at most one past the log; the
snapshot above the base), the snapshot held by the state (one it does not hold is `CutOkLe`'s). -/
def DropOk (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) : Prop :=
  k ≤ es.length ∧
  match snap with
  | none => k ≠ 0 → ∀ e0, es.head? = some e0 →
      uint.Z S.base.index' < uint.Z e0.Index' ∧ uint.nat e0.Index' ≤ S.last + 1
  | some sn => uint.Z S.base.index' < uint.Z sn.Metadata'.Index' ∧
      plogTermAt S.base S.ents sn.Metadata'.Index' = some sn.Metadata'.Term'

end dropDefs

section dropI
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- (2026-12-01, #66 T3b) **The drop witness against `D0` at `p`, of leaders up to `T`**: some
position at or below `p` new to `D0` (`DNew`) holds, in a leader's full log `X` of a term `L'` in
`[D0.term, T]`, the entry `f` that overwrote `D0` there; or `f` is a bootstrap position (`witE`'s
boot case). What the volatile state remembers of a truncation below the next batch's first
position (the `RawNode`'s `rawDrop`, the packet's "T3b"); `T` is the node's term (`L'` is the
truncating message's term), which never goes down. -/
def dropW (γ : RaftNames) (D0 : RaftState) (p T : w64) : IProp GF :=
  iprop(∃ f : entryID, ⌜uint.Z f.index' ≤ uint.Z p ∧ DNew D0 f⌝ ∗
    ((∃ (L' : w64) (X : List EntryM), leadFull γ L' X ∗
        ⌜uint.Z D0.term ≤ uint.Z L' ∧ uint.Z L' ≤ uint.Z T ∧
          plogTermAt base0 X f.index' = some f.term'⌝) ∨
      ⌜plogTermAt base0 γ.reBoot f.index' = some f.term'⌝))

instance dropW_persistent (γ : RaftNames) (D0 : RaftState) (p T : w64) :
    Persistent (dropW (GF := GF) γ D0 p T) := by
  unfold dropW; infer_instance

/-- A drop witness holds at any later position and of any larger term bound. -/
theorem dropW_mono (γ : RaftNames) (D0 : RaftState) (p p' T T' : w64) :
    uint.Z p ≤ uint.Z p' → uint.Z T ≤ uint.Z T' →
    ⊢ dropW (GF := GF) γ D0 p T -∗ dropW γ D0 p' T' := by
  intro Hp HT
  unfold dropW
  iintro ⟨%f, %Hf, Hw⟩
  iexists f
  isplitr; · ipureintro; exact ⟨by omega, Hf.2⟩
  icases Hw with (⟨%L', %X, #HX, %HL⟩ | %Hb)
  · ileft; iexists L', X; iframe HX; ipureintro; exact ⟨HL.1, by omega, HL.2.2⟩
  · iright; ipureintro; exact Hb

/-- **A drop witness from a leader's full log** (what a truncating `MsgApp`/`MsgSnap` of leader
`L'` gives the receiver: the message's log holds the new entry `f`, `L'` the node's term `T`). -/
theorem dropW_intro (γ : RaftNames) (D0 : RaftState) (p T L' : w64) (X : List EntryM) (f : entryID) :
    uint.Z f.index' ≤ uint.Z p → DNew D0 f →
    uint.Z D0.term ≤ uint.Z L' → uint.Z L' ≤ uint.Z T → plogTermAt base0 X f.index' = some f.term' →
    ⊢ leadFull (GF := GF) γ L' X -∗ dropW γ D0 p T := by
  intro Hp Hn HL0 HLT HX
  iintro #H
  unfold dropW
  iexists f
  isplitr; · ipureintro; exact ⟨Hp, Hn⟩
  ileft; iexists L', X; iframe H; ipureintro; exact ⟨HL0, HLT, HX⟩

/-- (2026-12-01, #66 T3b) **A lag cut's snapshot certificate**: with a snapshot, a leader's full log
of a term at most `T` holding it, with that leader's commit certificate at its index (`cutWit`'s
snapshot part, bounded by the cut state's term). -/
def dropSnapCert (γ : RaftNames) (snap : Option SnapshotM) (T : w64) : IProp GF :=
  match snap with
  | some sn => iprop(∃ (L'' : w64) (Y : List EntryM), leadFull γ L'' Y ∗
      ⌜uint.Z L'' ≤ uint.Z T ∧ plogTermAt base0 Y sn.Metadata'.Index' = some sn.Metadata'.Term'⌝ ∗
      commitIn γ Y sn.Metadata'.Index' L'')
  | none => iprop(True)

instance dropSnapCert_persistent (γ : RaftNames) (snap : Option SnapshotM) (T : w64) :
    Persistent (dropSnapCert (GF := GF) γ snap T) := by
  unfold dropSnapCert; cases snap <;> infer_instance


/-- A snapshot certificate holds of any larger term bound. -/
theorem dropSnapCert_mono (γ : RaftNames) (snap : Option SnapshotM) (T T' : w64) :
    uint.Z T ≤ uint.Z T' → ⊢ dropSnapCert (GF := GF) γ snap T -∗ dropSnapCert γ snap T' := by
  intro HT
  unfold dropSnapCert
  cases snap with
  | none => iintro _; itrivial
  | some sn =>
    iintro ⟨%L'', %Y, #HY, %Hp, #Hc⟩
    iexists L'', Y
    iframe HY Hc
    ipureintro; exact ⟨by omega, Hp.2⟩

/-- (2026-12-01, #66 T3b) **A snapshot's commit certificate, by its id** (`dropSnapCert`'s body): a
leader's full log of a term at most `T` holding `x`, with that leader's commit certificate at `x`'s
index. What a restore records of the `MsgSnap` it restored (`rawDrop`). -/
def dropSnapCertId (γ : RaftNames) (x : entryID) (T : w64) : IProp GF :=
  iprop(∃ (L'' : w64) (Y : List EntryM), leadFull γ L'' Y ∗
    ⌜uint.Z L'' ≤ uint.Z T ∧ plogTermAt base0 Y x.index' = some x.term'⌝ ∗ commitIn γ Y x.index' L'')

instance dropSnapCertId_persistent (γ : RaftNames) (x : entryID) (T : w64) :
    Persistent (dropSnapCertId (GF := GF) γ x T) := by
  unfold dropSnapCertId; infer_instance

theorem dropSnapCertId_mono (γ : RaftNames) (x : entryID) (T T' : w64) :
    uint.Z T ≤ uint.Z T' → ⊢ dropSnapCertId (GF := GF) γ x T -∗ dropSnapCertId γ x T' := by
  intro HT
  unfold dropSnapCertId
  iintro ⟨%L'', %Y, #HY, %Hp, #Hc⟩
  iexists L'', Y
  iframe HY Hc
  ipureintro; exact ⟨by omega, Hp.2⟩

theorem dropSnapCert_of_id (γ : RaftNames) (sn : SnapshotM) (T : w64) :
    ⊢ dropSnapCertId (GF := GF) γ (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') T -∗
      dropSnapCert γ (some sn) T := by
  unfold dropSnapCertId dropSnapCert
  iintro H; iexact H

end dropI

section dropBnds
variable [GooseExts]

/-- (2026-12-01, #66 T3b) **The batch's bounds against the durable state it is cut from**, as the
`Ready` hands them out: its snapshot above the base; without one, its first entry above the base and
at most one past the log. With a write point's range (`k ≤ es.length`) they are `DropOk`'s and
`CutOkLe`'s bounds, so a client discharges the cut laws' premises with no log check. -/
def DropBnds (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) : Prop :=
  match snap with
  | some sn => uint.Z S.base.index' < uint.Z sn.Metadata'.Index'
  | none => ∀ e0, es.head? = some e0 →
      uint.Z S.base.index' < uint.Z e0.Index' ∧ uint.nat e0.Index' ≤ S.last + 1

/-- (2026-12-01, #66 T3b) **The durable state holds the batch's first entry, or its snapshot**
(above its base): where the cut needs the drop witness (`DropOk`), the conflict clause of
`CutOk`/`CutOkLe` failing. -/
def DropHeld (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) : Prop :=
  match snap with
  | some sn => plogTermAt S.base S.ents sn.Metadata'.Index' = some sn.Metadata'.Term'
  | none => ∃ e0, es.head? = some e0 ∧ plogTermAt S.base S.ents e0.Index' = some e0.Term'

instance DropHeld_dec (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) :
    Decidable (DropHeld S snap es) := by
  unfold DropHeld
  cases snap with
  | some _ => infer_instance
  | none =>
    cases es with
    | nil => exact isFalse (by simp)
    | cons e0 _ =>
      exact if h : plogTermAt S.base S.ents e0.Index' = some e0.Term' then
        isTrue ⟨e0, rfl, h⟩ else isFalse (by rintro ⟨e, he, h'⟩; cases he; exact h h')

/-- Within the bounds and the range, a batch whose first entry (or snapshot) the durable state holds
is cut where `DropOk` allows. -/
theorem DropOk.of_bnds {S : RaftState} {snap : Option SnapshotM} {es : List EntryM} {k : Nat}
    (Hk : k ≤ es.length) (Hb : DropBnds S snap es) (Hh : DropHeld S snap es) :
    DropOk S snap es k := by
  refine ⟨Hk, ?_⟩
  cases snap with
  | none => intro _ e0 he0; exact Hb e0 he0
  | some sn => exact ⟨Hb, Hh⟩

/-- Within the bounds and the range, a batch whose first entry (or snapshot) the durable state does
not hold is cut where `CutOkLe` allows. -/
theorem CutOkLe.of_bnds {S : RaftState} {snap : Option SnapshotM} {es : List EntryM} {k : Nat}
    (Hk : k ≤ es.length) (Hb : DropBnds S snap es) (Hh : ¬ DropHeld S snap es) :
    CutOkLe S snap es k := by
  refine ⟨Hk, ?_⟩
  cases snap with
  | none =>
    intro _ e0 he0
    exact ⟨(Hb e0 he0).1, (Hb e0 he0).2, fun h => Hh ⟨e0, he0, h⟩⟩
  | some sn => exact ⟨Hb, Hh⟩

/-- ... and where `CutOk` allows, part way through its entries. -/
theorem CutOk.of_bnds {S : RaftState} {snap : Option SnapshotM} {es : List EntryM} {k : Nat}
    (Hk : k = 0 ∨ k < es.length) (Hb : DropBnds S snap es) (Hh : ¬ DropHeld S snap es) :
    CutOk S snap es k := by
  have H := CutOkLe.of_bnds (k := k) (by rcases Hk with h | h <;> omega) Hb Hh
  exact ⟨Hk, H.2⟩

end dropBnds

section dropRdy
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- (2026-12-01, #66 T3b) **What the `Ready` hands out for a cut of its batch without a log
check**: the batch's bounds (`DropBnds`) and, when the durable state `D` it is cut from holds the
batch's first entry or snapshot (`DropHeld`), a drop witness at the batch's first position and the
snapshot's commit certificate, of leaders up to the `Ready`'s term `T` (the `RawNode`'s `rawDrop`,
`InvRawnode.lean`). -/
def dropRdy (γ : RaftNames) (D : RaftState) (T : w64) (snap : Option SnapshotM) (es : List EntryM) :
    IProp GF :=
  iprop(⌜DropBnds D snap es⌝ ∗
    □ (⌜DropHeld D snap es⌝ -∗ dropW γ D (firstPos snap es) T ∗ dropSnapCert γ snap T))

instance dropRdy_persistent (γ : RaftNames) (D : RaftState) (T : w64) (snap : Option SnapshotM)
    (es : List EntryM) : Persistent (dropRdy (GF := GF) γ D T snap es) := by
  unfold dropRdy; infer_instance

/-- (2026-12-01, #66 T3b) **A `Ready`'s cut witnesses, as the `RawNode` hands them out**
(`ownRawNodeReady_handout`): the lag cut's (`lagWit`) and the drop witness's (`dropRdy`), against the
durable state `D` the batch is cut from, at the `Ready`'s term `T`. Carried to the node API's cut
laws by `readyCut` and `readyEnterAt`. -/
def lagWitD (γ : RaftNames) (id : w64) (D : RaftState) (T : w64) (snap : Option SnapshotM)
    (es : List EntryM) : IProp GF :=
  iprop(lagWit γ id D snap es ∗ dropRdy γ D T snap es)

instance lagWitD_persistent (γ : RaftNames) (id : w64) (D : RaftState) (T : w64)
    (snap : Option SnapshotM) (es : List EntryM) : Persistent (lagWitD (GF := GF) γ id D T snap es) := by
  unfold lagWitD; infer_instance

theorem lagWitD_lag (γ : RaftNames) (id : w64) (D : RaftState) (T : w64) (snap : Option SnapshotM)
    (es : List EntryM) : ⊢ lagWitD (GF := GF) γ id D T snap es -∗ lagWit γ id D snap es := by
  unfold lagWitD; iintro ⟨H, -⟩; iexact H

theorem lagWitD_drop (γ : RaftNames) (id : w64) (D : RaftState) (T : w64) (snap : Option SnapshotM)
    (es : List EntryM) : ⊢ lagWitD (GF := GF) γ id D T snap es -∗ dropRdy γ D T snap es := by
  unfold lagWitD; iintro ⟨-, H⟩; iexact H

end dropRdy

end EtcdGrove
end Perennial
