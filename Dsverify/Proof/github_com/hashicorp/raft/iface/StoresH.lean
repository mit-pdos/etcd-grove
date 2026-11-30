/-
Lean-first (no Rocq counterpart).

# #68 H2b, hook R9: the store contracts with the image hooks' tokens

`isLogStoreH`/`isStableStoreH`: `isLogStore`/`isStableStore` whose writes' atomic updates, at their commit,
take the store's evidence that the write is announced (`Ar op`) and give back the evidence that the
client's step was made (`Cl op`) (`iface/Img.lean`: raft passes `Ar` to the client's image law and returns
its `Cl`). A store that knows nothing of them is one with `Ar = True` (`isLogStore_H`, `isStableStore_H`:
every existing store, unchanged); the traced deployment's store wrapper hands its armed token as `Ar` and
gets the made token back as `Cl`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.iface.Stores

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft

open proto gprot

section stores
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- **The log store contract with the image hooks' tokens** (`isLogStore`'s, the writes' commits exchanging `Ar`/`Cl`). -/
def isLogStoreH (x : GoInterfaceOk) (own : LogAbs → IProp GF) (Wl : LogOp → IProp GF)
    (Ar Cl : LogOp → IProp GF) : IProp GF :=
  iprop(
    -- `LastIndex()`: `hi`, atomically
    □ (∀ (tid : Nat) (Φ : val → IProp GF),
        rtok tid -∗
        (|NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗
          (own A ={∅,⊤ \ ↑storeN}=∗ (rtok tid -∗ Φ (PairV #A.hi #interface.nil)))) -∗
        WP (App (Val #(methods x.ty go!"LastIndex" x.v)) (Val #())) {{ Φ }}) ∗
    -- `FirstIndex()`: some index, no error (raft uses it only as the start of a compaction)
    □ (∀ (tid : Nat) (Φ : val → IProp GF),
        rtok tid -∗ (∀ r : w64, rtok tid -∗ Φ (PairV #r #interface.nil)) -∗
        WP (App (Val #(methods x.ty go!"FirstIndex" x.v)) (Val #())) {{ Φ }}) ∗
    -- `GetLog(idx, ptr)`: a copy of the entry at `idx`, or `ErrLogNotFound`, atomically
    □ (∀ (idx : w64) (ptr : Loc) (lv0 : Log) (tid : Nat) (Φ : val → IProp GF),
        ptr ↦ lv0 -∗ rtok tid -∗
        (|NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗
          (own A ={∅,⊤ \ ↑storeN}=∗ ∀ err : GoInterface, getLogPost ptr (uint.nat idx) A.m err -∗
            rtok tid -∗ Φ #err)) -∗
        WP (App (App (Val #(methods x.ty go!"GetLog" x.v)) (Val #idx)) (Val #ptr)) {{ Φ }}) ∗
    -- `StoreLogs(sl)`: insert the entries `es` (pointed to by `ptrs`, at indexes `first..`), and
    -- write the staged commit index; committed (durable) at the atomic update, `W` lent till then
    □ (∀ (sl : GoSlice) (dq : DFrac) (ptrs : List Loc) (first : Nat) (es : RLog)
          (Φ : val → IProp GF),
        ⌜1 ≤ first ∧ ptrs.length = es.length ∧ first + es.length < 2 ^ 64⌝ -∗
        sl ↦*{dq} ptrs -∗
        ([∗list] k ↦ p ∈ ptrs, ∃ e, ⌜es[k]? = some e⌝ ∗ logPtr p (first + k) e) -∗
        Wl (.store first es) -∗
        (Wl (.store first es) -∗ |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗
          (own (A.store first es) ∗ Ar (.store first es) ={∅,⊤ \ ↑storeN}=∗
            Cl (.store first es) ∗ (sl ↦*{dq} ptrs -∗ Φ #interface.nil))) -∗
        WP (App (Val #(methods x.ty go!"StoreLogs" x.v)) (Val #sl)) {{ Φ }}) ∗
    -- `StoreLog(l)`: the same for one entry
    □ (∀ (p : Loc) (first : Nat) (e : Entry) (Φ : val → IProp GF),
        ⌜1 ≤ first ∧ first < 2 ^ 64⌝ -∗ logPtr p first e -∗ Wl (.store first [e]) -∗
        (Wl (.store first [e]) -∗ |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗
          (own (A.store first [e]) ∗ Ar (.store first [e]) ={∅,⊤ \ ↑storeN}=∗ Cl (.store first [e]) ∗ Φ #interface.nil)) -∗
        WP (App (Val #(methods x.ty go!"StoreLog" x.v)) (Val #p)) {{ Φ }}) ∗
    -- `DeleteRange(mn, mx)`: delete the entries at `mn..mx` (none if `mx < mn`); `LastIndex` is some
    -- value afterwards. (`mx < 2^64 - 1`: InmemStore's loop `j <= max` would not end.)
    □ (∀ (main : Bool) (mn mx : w64) (Φ : val → IProp GF),
        ⌜uint.nat mx < 2 ^ 64 - 1⌝ -∗ Wl (.del main (uint.nat mn) (uint.nat mx)) -∗
        (Wl (.del main (uint.nat mn) (uint.nat mx)) -∗ |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗
          (∀ hi' : w64, own (A.delete (uint.nat mn) (uint.nat mx) hi') ∗ Ar (.del main (uint.nat mn) (uint.nat mx))
            ={∅,⊤ \ ↑storeN}=∗ Cl (.del main (uint.nat mn) (uint.nat mx)) ∗ Φ #interface.nil)) -∗
        WP (App (App (Val #(methods x.ty go!"DeleteRange" x.v)) (Val #mn)) (Val #mx)) {{ Φ }}) ∗
    -- (hraft_robust L0) commit tracking: either the dynamic type is not a `CommitTrackingLogStore`,
    -- or `StageCommitIndex(idx)` sets `staged` (volatile, no window) and `GetCommitIndex()` returns
    -- the written index capped at `hi` (`readCi`), both atomically
    (⌜go.typeSetContains x.ty CommitTrackingLogStore.ty = false⌝ ∨
      ⌜go.typeSetContains x.ty CommitTrackingLogStore.ty = true⌝ ∗
      □ (∀ (idx : w64) (Φ : val → IProp GF),
          (|NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗ (own { A with staged := idx } ={∅,⊤ \ ↑storeN}=∗ Φ #interface.nil)) -∗
          WP (App (Val #(methods x.ty go!"StageCommitIndex" x.v)) (Val #idx)) {{ Φ }}) ∗
      □ (∀ (tid : Nat) (Φ : val → IProp GF),
          rtok tid -∗
          (|NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗
            (own A ={∅,⊤ \ ↑storeN}=∗ (rtok tid -∗ Φ (PairV #A.readCi #interface.nil)))) -∗
          WP (App (Val #(methods x.ty go!"GetCommitIndex" x.v)) (Val #())) {{ Φ }})))

instance isLogStoreH_persistent x own Wl Ar Cl : Persistent (isLogStoreH (GF := GF) x own Wl Ar Cl) := by
  unfold isLogStoreH; infer_instance

/-- **The stable store contract with the image hooks' tokens.** -/
def isStableStoreH (x : GoInterfaceOk) (own : StableAbs → IProp GF) (Ws : StableOp → IProp GF)
    (Ar Cl : StableOp → IProp GF) : IProp GF :=
  iprop(
    □ (∀ (key : GoSlice) (kb : List w8) (tid : Nat) (Φ : val → IProp GF),
        key ↦*□ kb -∗ rtok tid -∗
        (|NC={⊤ \ ↑storeN,∅}=> ▷ ∃ st, own st ∗
          (own st ={∅,⊤ \ ↑storeN}=∗ rtok tid -∗ Φ (PairV #((st.ints.lookup kb).getD (W64 0)) #interface.nil))) -∗
        WP (App (Val #(methods x.ty go!"GetUint64" x.v)) (Val #key)) {{ Φ }}) ∗
    □ (∀ (key : GoSlice) (kb : List w8) (v : w64) (Φ : val → IProp GF),
        key ↦*□ kb -∗ Ws (.setU kb v) -∗
        (Ws (.setU kb v) -∗ |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ st, own st ∗
          (own { st with ints := st.ints.insert kb v } ∗ Ar (.setU kb v) ={∅,⊤ \ ↑storeN}=∗
            Cl (.setU kb v) ∗ Φ #interface.nil)) -∗
        WP (App (App (Val #(methods x.ty go!"SetUint64" x.v)) (Val #key)) (Val #v)) {{ Φ }}) ∗
    □ (∀ (key : GoSlice) (kb : List w8) (tid : Nat) (Φ : val → IProp GF),
        key ↦*□ kb -∗ rtok tid -∗
        (|NC={⊤ \ ↑storeN,∅}=> ▷ ∃ st, own st ∗
          (own st ={∅,⊤ \ ↑storeN}=∗ rtok tid -∗
            ((∀ vb, ⌜st.bytes.lookup kb = some vb⌝ -∗
                ∀ s : GoSlice, s ↦*□ vb -∗ Φ (PairV #s #interface.nil)) ∧
             (⌜∀ vb, st.bytes.lookup kb = some vb → vb = []⌝ -∗
                ∀ err : GoInterface, isNotFoundErr err -∗
                  Φ (PairV #(Perennial.zero_val GoSlice) #err))))) -∗
        WP (App (Val #(methods x.ty go!"Get" x.v)) (Val #key)) {{ Φ }}) ∗
    □ (∀ (key vs : GoSlice) (kb vb : List w8) (Φ : val → IProp GF),
        key ↦*□ kb -∗ vs ↦*□ vb -∗ Ws (.set kb vb) -∗
        (Ws (.set kb vb) -∗ |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ st, own st ∗
          (own { st with bytes := st.bytes.insert kb vb } ∗ Ar (.set kb vb) ={∅,⊤ \ ↑storeN}=∗
            Cl (.set kb vb) ∗ Φ #interface.nil)) -∗
        WP (App (App (Val #(methods x.ty go!"Set" x.v)) (Val #key)) (Val #vs)) {{ Φ }}))

instance isStableStoreH_persistent x own Ws Ar Cl : Persistent (isStableStoreH (GF := GF) x own Ws Ar Cl) := by
  unfold isStableStoreH; infer_instance

/-! ## Every store is one with `Ar = True` -/

theorem au_drop {α : Type} (own : α → IProp GF) (f : α → α) (C Ψ : IProp GF) :
    (|NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗ (own (f A) ∗ iprop(True) ={∅,⊤ \ ↑storeN}=∗ C ∗ Ψ)) ⊢
      |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗ (own (f A) ={∅,⊤ \ ↑storeN}=∗ Ψ) := by
  iintro HAU
  iapply ncfupd_wand
  isplitl [HAU]; · iexact HAU
  iintro H
  inext
  icases H with ⟨%A, Ho, Hw⟩
  iexists A
  iframe Ho
  iintro Ho'
  imod Hw $$ [Ho'] with ⟨-, HΨ⟩
  · iframe
  imodintro; iexact HΨ

theorem au_drop_del (own : LogAbs → IProp GF) (mn mx : Nat) (C Ψ : IProp GF) :
    (|NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗
      (∀ hi' : w64, own (A.delete mn mx hi') ∗ iprop(True) ={∅,⊤ \ ↑storeN}=∗ C ∗ Ψ)) ⊢
      |NC={⊤ \ ↑storeN,∅}=> ▷ ∃ A, own A ∗ (∀ hi' : w64, own (A.delete mn mx hi') ={∅,⊤ \ ↑storeN}=∗ Ψ) := by
  iintro HAU
  iapply ncfupd_wand
  isplitl [HAU]; · iexact HAU
  iintro H
  inext
  icases H with ⟨%A, Ho, Hw⟩
  iexists A
  iframe Ho
  iintro %hi' Ho'
  imod Hw $$ %hi' [Ho'] with ⟨-, HΨ⟩
  · iframe
  imodintro; iexact HΨ

/-- **A log store** (`isLogStore`) is one with the image hooks' tokens, `Ar = True` (it drops `Cl`). -/
theorem isLogStore_H (x : GoInterfaceOk) (own : LogAbs → IProp GF) (Wl : LogOp → IProp GF)
    (Cl : LogOp → IProp GF) :
    isLogStore x own Wl ⊢ isLogStoreH x own Wl (fun _ => iprop(True)) Cl := by
  unfold isLogStore isLogStoreH
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, H7⟩
  isplitr; · iexact H1
  isplitr; · iexact H2
  isplitr; · iexact H3
  isplitr
  · iintro !> %sl %dq %ptrs %first %es %Φ %h Hsl Hp HW HAU
    iapply H4 $$ %sl %dq %ptrs %first %es %Φ %h Hsl Hp HW
    iintro HW
    iapply au_drop own (fun A => A.store first es) _ _
    iapply HAU $$ HW
  isplitr
  · iintro !> %p %first %e %Φ %h Hp HW HAU
    iapply H5 $$ %p %first %e %Φ %h Hp HW
    iintro HW
    iapply au_drop own (fun A => A.store first [e]) _ _
    iapply HAU $$ HW
  isplitr
  · iintro !> %main %mn %mx %Φ %h HW HAU
    iapply H6 $$ %main %mn %mx %Φ %h HW
    iintro HW
    iapply au_drop_del own (uint.nat mn) (uint.nat mx) _ _
    iapply HAU $$ HW
  iexact H7

/-- **A stable store** (`isStableStore`) is one with the image hooks' tokens, `Ar = True`. -/
theorem isStableStore_H (x : GoInterfaceOk) (own : StableAbs → IProp GF) (Ws : StableOp → IProp GF)
    (Cl : StableOp → IProp GF) :
    isStableStore x own Ws ⊢ isStableStoreH x own Ws (fun _ => iprop(True)) Cl := by
  unfold isStableStore isStableStoreH
  iintro ⟨#H1, #H2, #H3, #H4⟩
  isplitr; · iexact H1
  isplitr
  · iintro !> %key %kb %v %Φ Hk HW HAU
    iapply H2 $$ %key %kb %v %Φ Hk HW
    iintro HW
    iapply au_drop own (fun st => { st with ints := st.ints.insert kb v }) _ _
    iapply HAU $$ HW
  isplitr; · iexact H3
  iintro !> %key %vs %kb %vb %Φ Hk Hv HW HAU
  iapply H4 $$ %key %vs %kb %vb %Φ Hk Hv HW
  iintro HW
  iapply au_drop own (fun st => { st with bytes := st.bytes.insert kb vb }) _ _
  iapply HAU $$ HW

end stores

end github_com.hashicorp.raft

end Perennial
