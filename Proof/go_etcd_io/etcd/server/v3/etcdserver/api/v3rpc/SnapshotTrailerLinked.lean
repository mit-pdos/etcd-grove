/- One read of the checksum into a freshly zeroed buffer in copyAndVerifyDB. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotRestoreLinked
public import Proof.os.ReadEof
public import Proof.errors.ErrKnown

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Fs

/-- The buffer passed to the comparison after a read of k bytes. -/
def trailerBuffer (file : List w8) (k : Nat) : List w8 :=
  (file.drop (file.length - 32)).take k ++ List.replicate (32 - k) 0

variable [GooseExts] {D : Data} {T : Nat} {digest : List w8 → List w8} {file : List w8}

theorem RestoreInput.trailerBuffer_length (s : RestoreInput D T digest file) (k : Nat) :
    (trailerBuffer file k).length = 32 := by
  have := s.hasChecksum
  simp only [trailerBuffer, List.length_append, List.length_take, List.length_drop, List.length_replicate]
  omega

theorem RestoreInput.trailerBuffer_drop (s : RestoreInput D T digest file) (k : Nat) (hk : k ≤ 32) :
    (trailerBuffer file k).drop k = List.replicate (32 - k) 0 := by
  have := s.hasChecksum
  have hl : ((file.drop (file.length - 32)).take k).length = k := by
    rw [List.length_take, List.length_drop]; omega
  unfold trailerBuffer
  rw [List.drop_append_of_le_length (Nat.le_of_eq hl.symm),
    List.drop_eq_nil_of_le (Nat.le_of_eq hl), List.nil_append]

/-- A short read agrees with the digest exactly when its omitted tail was zero.
This compares lists directly and needs no collision assumption. -/
theorem RestoreInput.trailerBuffer_matches_iff (s : RestoreInput D T digest file)
    (k : Nat) (hk : k ≤ 32) :
    trailerBuffer file k = digest (file.take (file.length - 32)) ↔
      (file.drop (file.length - 32)).drop k = List.replicate (32 - k) 0 := by
  rw [← s.digestMatches]
  constructor
  · intro h
    rw [← h]
    exact s.trailerBuffer_drop k hk
  · intro h
    unfold trailerBuffer
    rw [← h, List.take_append_drop]

theorem RestoreInput.trailerBuffer_full (s : RestoreInput D T digest file) :
    trailerBuffer file 32 = digest (file.take (file.length - 32)) := by
  apply (s.trailerBuffer_matches_iff 32 (Nat.le_refl 32)).2
  rw [List.drop_eq_nil_of_le (by rw [List.length_drop]; omega)]
  rfl

/-- The full count, when returned, establishes exact equality to the digest
and a nil error. The Read contract alone does not guarantee that count. -/
theorem RestoreInput.readTrailer_full (s : RestoreInput D T digest file)
    {n : w64} {err : GoInterface} {k : Nat}
    (hr : n = W64 k ∧ k ≤ 32 ∧ (err = interface.nil ↔ 0 < k))
    (hn : n = W64 32) :
    err = interface.nil ∧ k = 32 ∧
      trailerBuffer file k = digest (file.take (file.length - 32)) := by
  obtain ⟨rfl, hk, herr⟩ := hr
  have he : k = 32 := by word
  subst k
  exact ⟨herr.mpr (by decide), rfl, s.trailerBuffer_full⟩

variable [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [os.Assumptions]

/-- The single Read after Seek(-32, 2). It may deliver a positive short
prefix on success. On an error the offset and all 32 zeroes are unchanged.
The caller receives the actual slice, the file resources and the error. -/
theorem RestoreInput.wp_readTrailerExact (s : RestoreInput D T digest file)
    (src : Loc) (fd : w64) (path : GoString) (r : OsFd) (sl : GoSlice)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG) (o : w64)
    (hfd : 0 ≤ fd.toInt) (hrd : r.readable = true)
    (hbs : bs.length = m.size) (he : bs.map Prod.fst = file)
    (ho : o = W64 ((file.length - 32 : Nat) : Int)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ osInv (GF := GF) ∗
       os.ownFile src fd path (DFrac.own 1) ∗ os.ownOff src o ∗
       sl ↦* (List.replicate 32 (0 : w8)) ∗ osFd fd (DFrac.own 1) r ∗
       osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs }}
      (App (Val (src @!! go.GoType.PointerType os.File.ty @!! go!"Read")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
       os.ownFile src fd path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) r ∗
       osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs ∗ osErrKnown err ∗
       ∃ k : Nat, ⌜n = W64 k ∧ k ≤ 32 ∧ (err = interface.nil ↔ 0 < k)⌝ ∗
         os.ownOff src (o + W64 k) ∗ sl ↦* trailerBuffer file k }} := by
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  have h32 : 32 ≤ file.length := by have := s.hasChecksum; omega
  iintro %Φ ⟨#Hio, #Hinv, Hs, Ho, Hsl, Hfd, Hm, Hb⟩ HΦ
  iapply Fs.wp_osMeta_size _ _ rfl r.ino qm m $$ Hm
  iintro %hmax Hm
  have hfit : file.length ≤ 0xffffffff000 := by rw [← hl, hbs]; exact hmax
  have hn : o.toNat = file.length - 32 := by word
  have hb : 0 ≤ o.toInt := by word
  ihave Hi := _root_.Perennial.io.isInit_access $$ Hio
  icases Hi with ⟨-, -, -, -, #HEOF, -⟩
  iunfold errors.newVar at HEOF
  icases HEOF with ⟨%xeof, #HEOF, -⟩
  wp_apply os.File.Read.wp_proofEof src fd path (DFrac.own 1) sl (List.replicate 32 0) o
    (DFrac.own 1) qm qb r m bs _ hfd hrd hb hbs (by rw [List.length_replicate]; word)
    $$ [Hs Ho Hsl Hfd Hm Hb] as %n %err ⟨Hs, Hfd, Hm, Hb, %k, %hk, Hsl, Ho, Her⟩
  · iframe; iframe #
  obtain ⟨rfl, hk32, -⟩ := hk
  rw [List.length_replicate] at hk32
  iapply HΦ
  iframe Hs Hfd Hm Hb
  rw [he, hn, List.drop_replicate]
  icases Her with (%h | %h | ⟨%hk0, %pe, %hpe, -, %e, %he0, Her⟩)
  · obtain ⟨rfl, hk⟩ := h
    have hp : 0 < k := hk.resolve_right (by simp)
    isplitr
    · iapply osErrKnown_nil
    iexists k
    unfold trailerBuffer
    iframe
    ipureintro; exact ⟨rfl, hk32, fun _ => hp, fun _ => rfl⟩
  · have := h.2.2.1
    omega
  · isplitl [Her]
    · iapply osErrKnown_pathErr _ e he0 $$ Her
    iexists k
    unfold trailerBuffer
    iframe
    ipureintro
    refine ⟨rfl, hk32, ?_, ?_⟩
    · rw [hpe]; intro h; cases h
    · have := hk0.1; omega

end Perennial.EtcdGrove.backend.SnapshotPipe
