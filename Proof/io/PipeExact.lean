/-
Resource transfers for the two unbuffered channels in io/pipe.go. The reader
activates the pipe only after measuring the snapshot. An acknowledgement or a
reader close then lets the writer take T, even before either end sees EOF.
-/
module

public import Spec.io.CopyNIf
public import Perennial.Golang.Theory.Chan.Idioms.Handshake
public import Perennial.Ghost.GhostVar

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.io.PipeExact

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std

/-- The common prefix, the outstanding slice loan and the right to take T. -/
structure Names where
  bytes : GName
  loan : GName
  ticket : GName

/-- The condition supplied on entry to Write by the measured snapshot. -/
def offered (size : Nat) (image : List w8 → Prop) (bs : List w8) : Prop :=
  bs.length ≤ size ∧ (bs.length = size → image bs)

theorem offered_take {size : Nat} {image : List w8 → Prop} {bs xs : List w8}
    (h : offered size image (bs ++ xs)) (k : Nat) :
    offered size image (bs ++ xs.take k) := by
  obtain ⟨hle, himage⟩ := h
  simp only [List.length_append] at hle
  constructor
  · simp only [List.length_append, List.length_take]; omega
  · intro he
    simp only [List.length_append, List.length_take] at he
    rw [List.take_of_length_le (by omega : xs.length ≤ k)]
    apply himage
    rw [List.length_append]; omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF]

/-- A persistent receipt for the reader's deposit. The acknowledgement and the
close broadcast can both carry this, even when Close races the first Read. -/
def ready (γ : Names) (T : IProp GF) : IProp GF :=
  inv nroot iprop(T ∨ ghostVar γ.ticket 1 ())

instance ready_persistent (γ : Names) (T : IProp GF) : Persistent (ready γ T) := by
  unfold ready; infer_instance

/-- The half of the stream position that travels on wrCh and back on rdCh. -/
def cursor (γ : Names) (bs : List w8) : IProp GF :=
  ghostVar γ.bytes (1 : Qp).half bs

/-- Before the first return, the writer has the unique ticket. After it, the
writer can spend T on closing the snapshot and keep ready for closing done. -/
def handover (γ : Names) (T : IProp GF) (c : Bool) : IProp GF :=
  if c then iprop(ready γ T ∗ T) else ghostVar γ.ticket 1 ()

abbrev Loan := List w8 × List w8 × GoSlice × DFrac

def idle (γ : Names) : IProp GF := iprop(∃ old : Loan, ghostVar γ.loan 1 old)

def writer (γ : Names) (T : IProp GF) (c : Bool) (bs : List w8) : IProp GF :=
  iprop(cursor γ bs ∗ idle γ ∗ handover γ T c)

def reader (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (bs : List w8) : IProp GF :=
  iprop(cursor γ bs ∗ ready γ T ∗ ⌜offered size image bs⌝)

theorem start (T : IProp GF) (size : Nat) (image : List w8 → Prop) (hs : 0 < size) :
    ⊢ |==> ∃ γ, writer γ T false [] ∗
      (T ={⊤}=∗ reader γ T size image []) := by
  imod ghostVar_alloc ([] : List w8) with ⟨%b, Hb⟩
  imod ghostVar_alloc (([] : List w8), ([] : List w8), (default : GoSlice), (DFrac.own 1))
    with ⟨%l, Hl⟩
  imod ghostVar_alloc () with ⟨%t, Ht⟩
  icases (ghostVar_split_half b 1 ([] : List w8)).1 $$ Hb with ⟨Hb, Hr⟩
  imodintro
  iexists ⟨b, l, t⟩
  unfold writer handover cursor reader ready
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold idle
  isplitl [Hb Ht Hl]
  · iframe Hb Ht; iexists _; iexact Hl
  iintro HT
  imod inv_alloc nroot ⊤ iprop(T ∨ ghostVar t 1 ()) $$ [HT] with #Hi
  · inext; ileft; iexact HT
  imodintro
  unfold cursor
  iframe Hr Hi
  ipureintro
  exact ⟨Nat.zero_le _, fun h => (Nat.ne_of_lt hs h).elim⟩

theorem claim (γ : Names) (T : IProp GF) (c : Bool) :
    ⊢ £ 1 -∗ handover γ T c -∗ ready γ T ={⊤}=∗ handover γ T true := by
  cases c
  · unfold handover ready
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hlc Ht #Hi
    iinv Hi with H Hclose
    imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc H with H
    icases H with (HT | Ht')
    · imod Hclose $$ [Ht] with -
      · inext; iright; iexact Ht
      imodintro
      iframe Hi HT
    · ihave %h := ghostVar_valid_2 γ.ticket () 1 () 1 $$ Ht Ht'
      exfalso
      have h1 := h.1
      rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
      grind
  · iintro - H -
    imodintro; iexact H

/-- The writer retains half of this record to check that rdCh returns precisely
the offered slice, at its original permission, even on a zero-byte copy. -/
def lent (γ : Names) (bs xs : List w8) (p : GoSlice) (dq : DFrac) : IProp GF :=
  ghostVar γ.loan (1 : Qp).half (bs, xs, p, dq)

variable [go.Semantics]

/-- Payload of wrCh. The whole remaining suffix is offered at each iteration. -/
def offer (γ : Names) (size : Nat) (image : List w8 → Prop) (p : GoSlice) : IProp GF :=
  iprop(∃ (bs xs : List w8) (dq : DFrac), cursor γ bs ∗ lent γ bs xs p dq ∗
    p ↦*{dq} xs ∗ ⌜offered size image (bs ++ xs)⌝)

/-- Payload of rdCh. The count is the number of bytes copied in this round. -/
def ack (γ : Names) (T : IProp GF) (n : w64) : IProp GF :=
  iprop(∃ (bs xs : List w8) (p : GoSlice) (dq : DFrac) (k : Nat),
    ⌜sint.Z n = k ∧ k ≤ xs.length⌝ ∗ ready γ T ∗ cursor γ (bs ++ xs.take k) ∗
    lent γ bs xs p dq ∗ p ↦*{dq} xs)

theorem send_offer (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (c : Bool) (bs xs : List w8) (p : GoSlice) (dq : DFrac)
    (h : offered size image (bs ++ xs)) :
    ⊢ writer γ T c bs -∗ p ↦*{dq} xs ==∗
      offer γ size image p ∗ lent γ bs xs p dq ∗ handover γ T c := by
  unfold writer idle offer lent
  iintro ⟨Hb, ⟨%old, Hl⟩, Ht⟩ Hp
  imod ghostVar_update (bs, xs, p, dq) γ.loan old $$ Hl with Hl
  icases (ghostVar_split_half γ.loan 1 (bs, xs, p, dq)).1 $$ Hl with ⟨Hl, Hl'⟩
  imodintro
  isplitr [Hl' Ht]
  · iexists bs, xs, dq
    iframe Hb Hl Hp
    ipureintro; exact h
  · iframe

/-- The reader can copy from the received slice. Returning that slice after copy
gives the new reader state and the acknowledgement, with no writer step needed. -/
theorem receive_offer (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (bs : List w8) (p : GoSlice) :
    reader γ T size image bs ∗ offer γ size image p ⊢
      ∃ (xs : List w8) (dq : DFrac), ⌜offered size image (bs ++ xs)⌝ ∗ p ↦*{dq} xs ∗
        ∀ (k : Nat) (n : w64), ⌜sint.Z n = k ∧ k ≤ xs.length⌝ →
          p ↦*{dq} xs ==∗ reader γ T size image (bs ++ xs.take k) ∗ ack γ T n := by
  unfold reader offer cursor ack
  iintro ⟨⟨Hr, #Hi, -⟩, ⟨%out, %xs, %dq, Hw, Hl, Hp, %h⟩⟩
  ihave %he := ghostVar_agree _ _ _ _ _ $$ Hr Hw
  subst out
  iexists xs, dq
  iframe %h Hp
  iintro %k %n %hk Hp
  imod ghostVar_update_halves (bs ++ xs.take k) γ.bytes bs bs $$ Hr Hw with ⟨Hr, Hw⟩
  imodintro
  unfold cursor
  isplitl [Hr]
  · iframe Hr Hi
    ipureintro; exact offered_take h k
  iexists bs, xs, p, dq, k
  iframe Hi Hw Hl Hp
  ipureintro; exact hk

omit [go.Semantics] in
/-- The handler can finish its counted read without waiting for the writer's
return, a nil WriteTo error or EOF. -/
theorem reader_bound (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (bs : List w8) :
    reader γ T size image bs ⊢ ⌜bs.length ≤ size ∧ (size ≤ bs.length → image bs)⌝ := by
  unfold reader
  iintro ⟨-, -, %h⟩
  ipureintro
  exact ⟨h.1, fun he => h.2 (Nat.le_antisymm h.1 he)⟩

theorem receive_ack (γ : Names) (T : IProp GF) (c : Bool) (bs xs : List w8)
    (p : GoSlice) (dq : DFrac) (n : w64) :
    ⊢ £ 1 -∗ handover γ T c -∗ lent γ bs xs p dq -∗ ack γ T n ={⊤}=∗
      ∃ k : Nat, ⌜sint.Z n = k ∧ k ≤ xs.length⌝ ∗ p ↦*{dq} xs ∗
        writer γ T true (bs ++ xs.take k) := by
  unfold ack lent writer idle
  iintro Hlc Ht Hl ⟨%out, %chunk, %q, %d, %k, %hk, #Hi, Hb, Hl', Hp⟩
  ihave %he := ghostVar_agree _ _ _ _ _ $$ Hl Hl'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  imod claim γ T c $$ Hlc Ht Hi with Ht
  imodintro
  iexists k
  iframe %hk Hp Hb Ht
  iexists _
  iapply (ghostVar_split_half γ.loan 1 _).2 $$ [$Hl $Hl']

omit [go.Semantics] in
/-- The done branch of either select in pipe.write, before lending a slice.
A reader close broadcasts ready. The writer may itself close only after taking T. -/
theorem writer_done (γ : Names) (T : IProp GF) (c : Bool) (bs : List w8) :
    ⊢ £ 1 -∗ writer γ T c bs -∗ ready γ T ={⊤}=∗ writer γ T true bs := by
  unfold writer
  iintro Hlc ⟨Hb, Hl, Ht⟩ #Hi
  imod claim γ T c $$ Hlc Ht Hi with Ht
  imodintro; iframe

/-- The writer receives the copy count on rdCh. The receive itself supplies
the later credit to open the reader's deposit. -/
theorem wp_receive_ack (γ : Names) (T : IProp GF) (c : Bool) (bs xs : List w8)
    (p : GoSlice) (dq : DFrac) (ch : Loc) (γch : ChanNames) :
    {{ isHandshake γch ch (ack γ T) iprop(True) ∗ handover γ T c ∗ lent γ bs xs p dq }}
      (App (Val (chan.receive go.int)) (Val #ch))
    {{ (n : w64), RET (PairV #n #true);
        ∃ k : Nat, ⌜sint.Z n = k ∧ k ≤ xs.length⌝ ∗ p ↦*{dq} xs ∗
          writer γ T true (bs ++ xs.take k) }} := by
  iintro %Φ ⟨#His, Ht, Hl⟩ HΦ
  ihave #Hch : isChan ch γch w64 $$ [His]
  · unfold isHandshake; icases His with ⟨$, -⟩
  iapply wp_fupd
  iapply chan.wp_receive (t := go.int) ch γch $$ Hch
  iintro ⟨Hlc1, Hlc2, Hlc3, -⟩
  iapply handshake_receive_au γch ch (ack γ T) iprop(True)
    (fun n ok => iprop(|={⊤}=> Φ (PairV #n #ok))) $$ [$Hlc1 $Hlc2] His []
  · itrivial
  inext
  iintro %n Ha
  imod receive_ack γ T c bs xs p dq n $$ Hlc3 Ht Hl Ha with H
  imodintro
  iapply HΦ
  iexact H

/-- On the reader side the acknowledgement is sent on rdCh after the copy.
The reader retains the image witness whether or not Write has returned. -/
theorem wp_send_ack (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (bs : List w8) (n : w64) (ch : Loc) (γch : ChanNames) :
    {{ isHandshake γch ch (ack γ T) iprop(True) ∗ reader γ T size image bs ∗ ack γ T n }}
      (App (App (Val (chan.send go.int)) (Val #ch)) (Val #n))
    {{ RET #(); reader γ T size image bs ∗ ⌜size ≤ bs.length → image bs⌝ }} := by
  iintro %Φ ⟨#His, Hr, Ha⟩ HΦ
  ihave %h := reader_bound γ T size image bs $$ Hr
  iapply wp_handshake_send (t := go.int) γch ch n (ack γ T) iprop(True) $$ [$His $Ha]
  inext
  iintro -
  iapply HΦ
  iframe Hr
  ipureintro; exact h.2

/-- The copy in pipe.read. Its return value, destination contents, updated
reader position and message for rdCh all name the same prefix. -/
theorem wp_copy_offer (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (bs : List w8) (p dst : GoSlice) (buf : List w8) :
    {{ reader γ T size image bs ∗ offer γ size image p ∗ dst ↦* buf }}
      (App (App (Val #(functions go.copy [go.GoType.SliceType go.byte])) (Val #dst)) (Val #p))
    {{ (n : w64), RET #n;
      ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ buf.length ∧
        ∃ tail, offered size image (bs ++ ys ++ tail)⌝ ∗
        dst ↦* (ys ++ buf.drop ys.length) ∗ reader γ T size image (bs ++ ys) ∗ ack γ T n }} := by
  iintro %Φ ⟨Hr, Ho, Hdst⟩ HΦ
  icases receive_offer γ T size image bs p $$ [$Hr $Ho] with ⟨%xs, %dq, %h, Hp, Hback⟩
  iapply wp_fupd
  wp_apply wp_slice_copy_int (V := w8) dst buf p xs dq $$ [$Hdst $Hp] as %n ⟨%hn, Hdst, Hp⟩
  have hk : sint.Z n = (xs.take buf.length).length ∧ (xs.take buf.length).length ≤ xs.length := by
    rw [List.length_take]; omega
  imod Hback $$ %(xs.take buf.length).length %n %hk Hp with ⟨Hr, Ha⟩
  have he : xs.take (xs.take buf.length).length = xs.take buf.length := by
    exact congrArg (List.take (xs.take buf.length).length) (List.take_append_drop buf.length xs).symm
      |>.trans List.take_left
  have hd : buf.drop (xs.take buf.length).length = buf.drop xs.length := by
    rw [List.length_take]
    by_cases hle : buf.length ≤ xs.length
    · rw [Nat.min_eq_left hle, List.drop_length, List.drop_eq_nil_of_le hle]
    · rw [Nat.min_eq_right (by omega)]
  rw [he]
  imodintro
  iapply HΦ
  iexists xs.take buf.length
  rw [hd]
  iframe Hdst Hr Ha
  ipureintro
  refine ⟨hk.1, by rw [List.length_take]; omega, xs.drop buf.length, ?_⟩
  rw [List.append_assoc, List.take_append_drop]
  exact h

/-- If done wins a select, wrCh did not take the offer. Recover the offered
slice and collect T even if no previous Write or Read completed. -/
theorem cancel_offer (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (c : Bool) (bs xs : List w8) (p : GoSlice) (dq : DFrac) :
    ⊢ £ 1 -∗ ready γ T -∗ offer γ size image p -∗ lent γ bs xs p dq -∗ handover γ T c
      ={⊤}=∗ p ↦*{dq} xs ∗ writer γ T true bs := by
  unfold offer lent
  iintro Hlc #Hi ⟨%out, %chunk, %d, Hb, Hl', Hp, -⟩ Hl Ht
  ihave %he := ghostVar_agree _ _ _ _ _ $$ Hl Hl'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, -, rfl⟩ := he
  iframe Hp
  iapply writer_done γ T c _ $$ Hlc [Hb Ht Hl Hl'] Hi
  unfold writer idle
  iframe Hb Ht
  iexists _
  iapply (ghostVar_split_half γ.loan 1 _).2 $$ [$Hl $Hl']

/-- State B of writerOkLeIf after a short write. -/
def broken (γ : Names) (T : IProp GF) (bs xs : List w8) : IProp GF :=
  iprop(∃ k, ⌜k < xs.length⌝ ∗ writer γ T true (bs ++ xs.take k))

omit [go.Semantics] in
/-- All branches of the measured WriteTo postcondition allow the writer to
close the snapshot and afterwards broadcast ready on done. -/
theorem returned (γ : Names) (T : IProp GF) :
    ((∃ bs, writer γ T true bs) ∨ (∃ bs xs, broken γ T bs xs)) ⊢
      T ∗ ready γ T ∗ idle γ ∗ ∃ bs, cursor γ bs := by
  unfold broken writer handover
  simp only [↓reduceIte]
  iintro H
  icases H with (⟨%bs, Hb, Hl, #Hi, HT⟩ | ⟨%bs, %xs, %k, -, Hb, Hl, #Hi, HT⟩)
  all_goals
    iframe HT Hi Hl
    iexists _; iexact Hb

/-- Reduce the measured writer contract to the Write body with its first
offer prepared. A nil error requires a full write. A full count with an error
still returns the writer in its resumable state, as required by CopyN. -/
theorem writer_ok (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (w : GoInterfaceOk) (E : GoInterface → IProp GF) :
    (□ ∀ (p : GoSlice) (dq : DFrac) (xs bs : List w8) (c : Bool),
      ⌜offered size image (bs ++ xs)⌝ →
      {{ offer γ size image p ∗ lent γ bs xs p dq ∗ handover γ T c }}
        (App (Val #(methods w.ty go!"Write" w.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ∃ k : Nat, p ↦*{dq} xs ∗ writer γ T true (bs ++ xs.take k) ∗
          ⌜sint.Z n = k ∧ k ≤ xs.length ∧ (err = GoInterface.nil → k = xs.length)⌝ ∗
          (⌜err = GoInterface.nil⌝ ∨ (fmtErrorOkOrNil err ∗ E err)) }}) ⊢
      io.writerOkLeIf w size (writer γ T) (broken γ T) E
        (fun bs => bs.length = size → image bs) := by
  iintro #Hw
  iunfold io.writerOkLeIf
  iintro !> %p %dq %xs %bs %c %h %Φ !> ⟨Hp, Hwr⟩ HΦ
  have ho : offered size image (bs ++ xs) := ⟨by rw [List.length_append]; exact h.1, h.2⟩
  imod send_offer γ T size image c bs xs p dq ho $$ Hwr Hp with Hpre
  iapply Hw $$ %p %dq %xs %bs %c %ho Hpre
  inext
  iintro %n %err ⟨%k, Hp, Hwr, %hk, He⟩
  iapply HΦ
  iframe Hp
  obtain ⟨hn, hle, hnil⟩ := hk
  by_cases he : err = GoInterface.nil
  · ileft
    have hfull := hnil he
    subst k
    rw [List.take_length]
    iframe Hwr
    ipureintro; exact ⟨he, hn⟩
  iright
  icases He with (%he' | ⟨Hf, HE⟩)
  · exact (he he').elim
  iframe %he Hf HE
  by_cases hfull : k = xs.length
  · iright
    subst k
    rw [List.take_length]
    iframe Hwr
    ipureintro; exact hn
  ileft
  isplitr
  · ipureintro; omega
  unfold broken
  iexists k
  iframe Hwr
  ipureintro; omega

end Perennial.EtcdGrove.io.PipeExact
