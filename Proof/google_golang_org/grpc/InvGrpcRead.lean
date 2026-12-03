/-
**Reading the model's wire** (#81, group C's transport, the readers of `models/grpc/model_wire.go`):
the vocabulary of the readers' specs (`readFull`, `readFrameKind`, `readPreface`, `readHeaderBlock`,
`readData`). Definitions and their laws; no axiom.

As `net/rpc`'s `readFull` (`Net/Spec/net/rpc/readFull.lean`) and `wire.ReadFull`, a reader reads
through a **reader predicate** `P got` (`got`: the bytes the call has read so far) and an
**accessor** (`wireReadAcc cn s P F`, persistent: used once per `Read`), which opens the end's
state and the direction towards it (`netEnd`, `netDir`) for a `Read` of `m` bytes and closes them at
what the read left (`ReadOutcome`), giving `P` of the bytes read, and `F` from a `Read` that failed
(not bytes). A reader of the protocol library (`GooseLang/Ext/Net/Proto.lean`) takes
`P got := recvTokL cn s Pr (R ++ got)` and the accessor `read_au` makes (`wireReadAcc_recvTokL`).
A reader that reads in several steps shifts its predicate by what it has read
(`wireReadAcc_shift`).

**The errors** (`wireReadErr`): `io.EOF`, `io.ErrUnexpectedEOF`, or the
`Read`'s `*OpError` of a failure kind (`net.resErr`, D14): what `readFull` returns besides `nil`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcWire
public import Net.Proof.net.Base
public import Perennial.Proof.io.Base
public import GooseLang.Ext.Net.Proto
public import Perennial.Golang.Theory.Plain

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

/-! ## Parsing a header block (`cutString`, `readHeaderBlock`) -/

/-- **The number a big-endian `uint32` encodes** (`binary.BigEndian.Uint32`): of the first four
bytes. -/
def be32v (q : List w8) : Nat := uint.nat (leToU32 (q.take 4).reverse)

theorem be32v_lt (q : List w8) : be32v q < 2 ^ 32 := by
  unfold be32v; have := (leToU32 (q.take 4).reverse).isLt; simpa using this

theorem be32v_be32 (n : Nat) (rest : List w8) (h : n < 2 ^ 32) : be32v (be32 n ++ rest) = n := by
  unfold be32v
  have hb : be32 n = (u32Le (W32 n)).reverse := by
    rw [u32Le_reverse]; congr 1; simp [uint.nat]; omega
  rw [List.take_left' (by simp), hb, List.reverse_reverse, u32Le_to_word]
  simp [uint.nat]; omega

theorem be32_be32v (q : List w8) (h : q.length = 4) : be32 (be32v q) = q := by
  unfold be32v
  rw [List.take_of_length_le (by omega), ← u32Le_reverse, leToU32_le _ (by simp [h]),
    List.reverse_reverse]

/-- **`cutString`'s parse**: a length-prefixed string and what follows it, if `p` has them. -/
def cutStr (p : List w8) : Option (GoString × List w8) :=
  if p.length < 4 then none
  else if p.length - 4 < be32v p then none
  else some ((p.drop 4).take (be32v p), p.drop (4 + be32v p))

theorem cutStr_enc (x rest : List w8) (h : x.length < 2 ^ 32) :
    cutStr (be32 x.length ++ x ++ rest) = some (x, rest) := by
  unfold cutStr
  rw [List.append_assoc, be32v_be32 _ _ h]
  simp only [List.length_append, be32_length]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  simp [List.drop_append, List.take_append]

/-- **The fields' parse** (`readHeaderBlock`'s loop): `c` fields, each two length-prefixed strings,
and nothing after them. -/
def parseFields : Nat → List w8 → Option (List (GoString × GoString))
  | 0, p => if p = [] then some [] else none
  | c + 1, p => match cutStr p with
    | none => none
    | some (k, r) => match cutStr r with
      | none => none
      | some (v, r') => (parseFields c r').map ((k, v) :: ·)

/-- **A header block's parse**, from its bytes after its length (`readHeaderBlock`: the count,
then the fields). -/
def parseBlock (q : List w8) : Option (List (GoString × GoString)) :=
  if q.length < 4 then none else parseFields (be32v q) (q.drop 4)

theorem parseFields_enc : ∀ (fs : List (GoString × GoString)) (rest : List w8),
    (∀ f ∈ fs, f.1.length < 2 ^ 32 ∧ f.2.length < 2 ^ 32) →
    parseFields fs.length ((fs.map fieldBytes).flatten ++ rest) =
      if rest = [] then some fs else none
  | [], rest, _ => by simp [parseFields]
  | f :: fs, rest, hb => by
    have ⟨h1, h2⟩ := hb f (by simp)
    simp only [List.length_cons, List.map_cons, List.flatten_cons, parseFields, fieldBytes,
      List.append_assoc]
    rw [show be32 f.1.length ++ (f.1 ++ (be32 f.2.length ++ (f.2 ++
        ((fs.map fieldBytes).flatten ++ rest)))) =
        be32 f.1.length ++ f.1 ++ (be32 f.2.length ++ (f.2 ++ ((fs.map fieldBytes).flatten ++ rest)))
        by simp, cutStr_enc _ _ h1]
    simp only
    rw [show be32 f.2.length ++ (f.2 ++ ((fs.map fieldBytes).flatten ++ rest)) =
        be32 f.2.length ++ f.2 ++ ((fs.map fieldBytes).flatten ++ rest) by simp, cutStr_enc _ _ h2]
    simp only
    rw [parseFields_enc fs rest (fun g hg => hb g (by simp [hg]))]
    split <;> simp

/-- The bytes of a header block's fields. -/
theorem fieldsBytes_length (fs : List (GoString × GoString)) :
    ((fs.map fieldBytes).flatten).length = (fs.map fun f => 8 + f.1.length + f.2.length).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, ih, fieldBytes,
      be32_length]
    omega

/-- **A well-formed header block parses to its fields**: its bytes after the kind are its length
`q.length` and `q`, which `parseBlock` parses back. -/
theorem headerBlock_parse (k : w8) (fs : List (GoString × GoString)) (h : headOk fs) :
    ∃ q, headerBlock k fs = k :: (be32 q.length ++ q) ∧ 4 ≤ q.length ∧ q.length < 2 ^ 32 ∧
      parseBlock q = some fs := by
  refine ⟨be32 fs.length ++ (fs.map fieldBytes).flatten, ?_, ?_, ?_, ?_⟩
  · simp only [headerBlock, List.length_append, be32_length, fieldsBytes_length, List.cons_append,
      List.append_assoc]
  · simp
  · simp only [List.length_append, be32_length, fieldsBytes_length]; exact h
  · unfold parseBlock
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)), be32v_be32 _ _ (headOk_length h)]
    simp only [List.drop_left' (be32_length _)]
    rw [← List.append_nil ((fs.map fieldBytes).flatten),
      parseFields_enc fs [] (headOk_field h)]
    simp

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The read accessor** (persistent): for the reader predicate `P` of the end `s` of `cn`, each
`Read` of `m` bytes opens the end's state and the direction towards it, and closes them at what
the read left, giving `P` of the bytes read so far, and `F` from a `Read` that failed. -/
def wireReadAcc (cn : Nat) (s : Bool) (P : List w8 → IProp GF) (F : IProp GF) : IProp GF :=
  iprop(□ (∀ (got : List w8) (m : Nat), P got -∗
    |={⊤,∅}=> ∃ st d, netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st ∗
      netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn (!s) d ∗
      ∀ r d', ⌜ReadOutcome st d m r d'⌝ -∗
        netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st -∗
        netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn (!s) d' ={∅,⊤}=∗
          P (got ++ r.got) ∗ (⌜∀ bs, r ≠ .bytes bs⌝ -∗ F)))

instance wireReadAcc_persistent (cn : Nat) (s : Bool) (P : List w8 → IProp GF) (F : IProp GF) :
    Persistent (wireReadAcc cn s P F) := by
  unfold wireReadAcc; infer_instance

/-- A reader that has read `g0` reads on through the predicate shifted by it. -/
theorem wireReadAcc_shift (cn : Nat) (s : Bool) (P : List w8 → IProp GF) (F : IProp GF)
    (g0 : List w8) :
    wireReadAcc cn s P F ⊢ wireReadAcc cn s (fun g => P (g0 ++ g)) F := by
  iintro #Hacc
  unfold wireReadAcc
  imodintro
  iintro %g %m Hg
  imod Hacc $$ %(g0 ++ g) %m Hg with ⟨%st, %d, HE, HD, Hcl⟩
  imodintro
  iexists st, d
  iframe HE HD
  iintro %r %d' %Hrd HE HD
  dsimp only
  rw [← List.append_assoc]
  iapply Hcl $$ %r %d' %Hrd HE HD

/-- **The accessor of a protocol reader** (`GooseLang/Ext/Net/Proto.lean`): the reader predicate
`recvTokL cn s Pr (R0 ++ got)`, after `R0`, through `read_au`; a failed `Read` gives nothing. -/
theorem wireReadAcc_recvTokL [π : NetProtoGS] (cn : Nat) (s : Bool) (Pr : Proto GF) (R0 : List w8) :
    ⊢ wireReadAcc cn s (fun got => recvTokL (Gg := hG.goose_globalGS) cn s Pr (R0 ++ got))
      iprop(True) := by
  unfold wireReadAcc
  imodintro
  iintro %got %m HP
  imod read_au (Gg := hG.goose_globalGS) cn s _ _ m $$ HP with ⟨%st, %d, Hst, Hd, Hk⟩
  imodintro
  iexists st, d
  iframe Hst Hd
  iintro %r %d' %Hro Hst Hd
  imod Hk $$ %r %d' %Hro Hst Hd with ⟨HP, -⟩
  imodintro
  dsimp only
  rw [← List.append_assoc]
  iframe HP
  iintro -
  ipureintro; trivial

/-- **A failed read's error** (persistent): `io.EOF`'s value `eof`, `io.ErrUnexpectedEOF`'s `ueof`,
or the `Read`'s `*OpError` of a failure kind (`la`, `ra`: the end's addresses; `ed`:
`poll.ErrDeadlineExceeded`'s value). -/
def wireReadErr (la ra eof ueof ed : GoInterface) (err : GoInterface) : IProp GF :=
  iprop(⌜err = eof ∨ err = ueof⌝ ∨
    ∃ k, net.resErr (some k) go!"read" la ra (some ed) (· = go!"read") err)

instance wireReadErr_persistent (la ra eof ueof ed : GoInterface) (err : GoInterface) :
    Persistent (wireReadErr (GF := GF) la ra eof ueof ed err) := by
  unfold wireReadErr; infer_instance

/-- A failed read's error is not `nil` (`io`'s errors are `errors.New`'s, the `Read`'s an
`*OpError`). -/
theorem wireReadErr_ne_nil [_root_.Perennial.io.Assumptions] [net.Assumptions] (la ra eof ueof ed err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ globalAddr io.EOF ↦□ eof ∗
        globalAddr io.ErrUnexpectedEOF ↦□ ueof ∗ wireReadErr la ra eof ueof ed err ⊢
      ⌜err ≠ interface.nil⌝ := by
  iintro ⟨#Hio, #Heof, #Hueof, HE⟩
  ihave #Hi := io.isInit_access $$ Hio
  icases Hi with ⟨-, -, -, -, HEOF, HUEOF, -⟩
  unfold errors.newVar
  icases HEOF with ⟨%x1, #Hx1, -⟩
  icases HUEOF with ⟨%x2, #Hx2, -⟩
  icombine Heof Hx1 gives %H1
  icombine Hueof Hx2 gives %H2
  subst H1 H2
  unfold wireReadErr
  icases HE with (%H | ⟨%k, HE⟩)
  · ipureintro; rcases H with H | H <;> rw [H] <;> simp [interface.mkOk]
  · icases net.resErr_netErr _ _ _ _ _ _ _ $$ HE with %Hne
    ipureintro; exact net.netErr_ne_nil (Hne.2 (by simp))

/-- A whole byte array as the slice `a[0:n]`. -/
theorem grpcArray_slice0 (l : Loc) (n : Int) (a : GoArray w8 n) (hn : n < 2 ^ 63) :
    (l ↦ a : IProp GF) ⊢
      slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 n - W64 0) (W64 n - W64 0) ↦* a.arr := by
  iintro Ha
  icases array_len _ _ _ _ $$ Ha with %Hlen
  have h0 : sint.Z (W64 0) = 0 := rfl
  rw [h0, go.arrayIndexRef_0, show W64 n - W64 0 = W64 n by simp]
  iapply slice_array l n a (by omega) $$ Ha

/-- Back: the slice `a[0:n]` as the array. -/
theorem grpcSlice0_array (l : Loc) (n : Int) (vs : List w8) (hn : 0 < n ∧ n < 2 ^ 63) :
    (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 n - W64 0) (W64 n - W64 0) ↦* vs : IProp GF) ⊢
      l ↦ (array.mk n vs : GoArray w8 n) := by
  have h0 : sint.Z (W64 0) = 0 := rfl
  rw [h0, go.arrayIndexRef_0, show W64 n - W64 0 = W64 n by simp]
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H | ⟨H, %_⟩)
  · exfalso
    obtain ⟨H, _⟩ := H
    have := congrArg GoSlice.len H
    simp only [slice.nil] at this
    revert this; word
  · have : sint.Z (W64 n) = n := by word
    simp only
    rw [this]
    iexact H

/-- A load of the `i`-th byte of a byte array. -/
theorem grpc_wp_load_arr (l : Loc) (n : Int) (a : GoArray w8 n) (dq : DFrac) (i : Int)
    (hi : 0 ≤ i ∧ i < n) :
    {{ (l ↦{dq} a : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.byte))) (Val #(arrayIndexRef w8 i l)))
    {{ RET #(a.arr.getD i.toNat 0); l ↦{dq} a }} := by
  iintro %Φ Ha HΦ
  obtain ⟨arr⟩ := a
  icases array_len _ _ _ _ $$ Ha with %Hlen
  have hlk : arr[i.toNat]? = some (arr.getD i.toNat 0) := by
    rw [List.getElem?_eq_getElem (by omega)]; simp [List.getD, List.getElem?_eq_getElem (show i.toNat < arr.length by omega)]
  icases array_acc _ i dq n ⟨arr⟩ (arr.getD i.toNat 0) hi.1 hlk $$ Ha with ⟨Hv, Ha⟩
  wp_apply IntoValTyped.wp_load (t := go.byte) _ _ _ $$ Hv as Hv
  iapply HΦ
  ihave Ha := Ha $$ Hv
  rw [list_set_lookup_self arr i.toNat _ hlk]
  iexact Ha

end defs

end EtcdGrove
end Perennial
