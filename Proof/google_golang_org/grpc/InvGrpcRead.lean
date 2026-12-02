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
