/- The data frames of Maintenance.Snapshot end with zero remaining.
The checksum is a separate message with the same remaining count. -/
module

public import Proof.go_etcd_io.bbolt.MeasuredAlignment
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SnapshotPipeLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotChunkLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode EtcdPb

section alignment
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

theorem reader_aligned (sp pr : Loc) (D : Data) (γ : GName) (T size : Nat) (π : io.PipeExact.Names) :
    forReader (GF := GF) sp pr D γ T size π ⊢
      forReader sp pr D γ T size π ∗ ⌜size % 4096 = 0⌝ := by
  unfold forReader measuredShare
  iintro ⟨⟨%tx, %γd, Ha, Hg, Hl, Hm, Hle⟩, Hrest⟩
  ihave ⟨Hm, %hs⟩ := bbolt.Tx.Size.specExact.measured.aligned tx size _ $$ Hm
  iframe %hs
  isplitl [Ha Hg Hl Hm Hle]
  · iexists tx, γd; iframe Ha Hg Hl Hm Hle
  iexact Hrest

end alignment

/-- One version string, but a fresh term and leader sample for each frame. -/
def frame (cid mid term leader left : w64) (bs ver : List w8) : SnapshotRespC :=
  ⟨some ⟨cid, mid, W64 0, term, leader, []⟩, left, bs, ver, []⟩

def payload (xs : List SnapshotRespC) : List w8 := xs.flatMap SnapshotRespC.blob

def delivered (xs : List SnapshotRespC) : List (Option SnapshotRespC) :=
  (xs.map snapshotRespEnc).map snapshotRespDecodeC

/-- The framed bytes agree with bbolt's measured stream. In particular
an early EOF with a partial ReadFull does not by itself justify exit. -/
structure Sent [GooseExts] (D : Data) (T size : Nat) (ver : List w8)
    (total sent : w64) (xs : List SnapshotRespC) : Prop where
  measured : sint.Z total = size
  align : size % 4096 = 0
  count : sint.Z sent = (payload xs).length
  bound : (payload xs).length ≤ size
  advertised : ∀ y ys, xs = y :: ys → (y.blob.length : Int) + sint.Z y.remainingBytes = size
  exactAtEnd : size ≤ (payload xs).length → image D T (payload xs)
  wire : delivered xs = xs.map some
  version : ∀ x ∈ xs, x.version = ver

variable [GooseExts]

theorem Sent.start (D : Data) (T size : Nat) (ver : List w8) (total : w64)
    (ht : sint.Z total = size) (ha : size % 4096 = 0) (hs : 0 < size) :
    Sent D T size ver total (W64 0) [] := by
  refine ⟨ht, ha, by decide, Nat.zero_le _, by simp, ?_, rfl, ?_⟩
  · intro h; change size ≤ 0 at h; omega
  · simp

/-- Advance by precisely the ReadFull result. No strict progress is required. -/
theorem Sent.push {D : Data} {T size : Nat} {ver : List w8} {total sent : w64}
    {xs : List SnapshotRespC} (s : Sent D T size ver total sent xs)
    (cid mid term leader n : w64) (ys : List w8)
    (hv : models_lab.pbcodec.utf8Valid ver = true)
    (hfit : 72 + 32 * 1024 + EtcdPb.lenSize ver < 2 ^ 63)
    (hn : sint.Z n = ys.length) (hb : ys.length ≤ 32 * 1024)
    (hle : (payload xs).length + ys.length ≤ size)
    (hi : size ≤ (payload xs).length + ys.length → image D T (payload xs ++ ys)) :
    let left := total - (sent + n)
    let y := frame cid mid term leader left ys ver
    Sent D T size ver total (sent + n) (xs ++ [y]) ∧
      sint.Z left = ((size - (payload (xs ++ [y])).length : Nat) : Int) := by
  intro left y
  obtain ⟨hc, hl, -⟩ := sent_step D T size (payload xs) ys total sent n s.measured s.count hn hle hi
  have he : payload (xs ++ [y]) = payload xs ++ ys := by simp [payload, y, frame]
  refine ⟨⟨s.measured, s.align, he.symm ▸ hc, ?_, ?_, ?_, ?_, ?_⟩, by rw [he]; exact hl⟩
  · rw [he, List.length_append]; exact hle
  · intro z zs hz
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hz
      rw [← hz.1]
      change (ys.length : Int) + sint.Z (total - (sent + n)) = size
      change (payload []).length + ys.length ≤ size at hle
      rw [hl]
      simp [payload] at hle ⊢
      omega
    | cons a tail =>
      obtain ⟨rfl, -⟩ := List.cons.inj hz
      exact s.advertised _ _ rfl
  · rw [he, List.length_append]; exact hi
  · have hy : snapshotRespDecodeC (snapshotRespEnc y) = some y :=
      (snapshotChunk_wire cid mid term leader left ys ver hb hv (by omega)).2
    have hx := s.wire
    unfold delivered at hx ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, hx, hy]
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact s.version _ hz
    obtain rfl := List.mem_singleton.mp hz
    rfl

/-- What the restore code observes in a complete copy. Checksum detection
uses the file length modulo 512. Truncation keeps the exact bbolt image.
The digest is an arbitrary function with 32-byte output. -/
structure RestoreInput (D : Data) (T : Nat) (digest : List w8 → List w8) (file : List w8) : Prop where
  fits : file.length < 2 ^ 63
  hasChecksum : file.length % 512 = 32
  imageAfterTruncate : image D T (file.take (file.length - 32))
  digestMatches : file.drop (file.length - 32) = digest (file.take (file.length - 32))

/-- The final send is justified by the loop exit, after all data frames.
The checksum trailer itself is separate even if the last data frame had
zero RemainingBytes. This statement concerns successful in-order delivery. -/
theorem Sent.finish {D : Data} {T size : Nat} {ver : List w8} {total sent : w64}
    {xs : List SnapshotRespC} (s : Sent D T size ver total sent xs)
    (hdone : sint.Z (total - sent) ≤ 0)
    (cid mid term leader : w64) (digest : List w8 → List w8)
    (hsize : ∀ bs, (digest bs).length = 32)
    (hv : models_lab.pbcodec.utf8Valid ver = true)
    (hfit : 72 + 32 * 1024 + EtcdPb.lenSize ver < 2 ^ 63) :
    let y := frame cid mid term leader (W64 0) (digest (payload xs)) ver
    delivered (xs ++ [y]) = (xs ++ [y]).map some ∧
      (∀ x ∈ xs ++ [y], x.version = ver) ∧
      RestoreInput D T digest (payload (xs ++ [y])) := by
  intro y
  have ht := s.measured
  have hc := s.count
  have hb := s.bound
  have he : (payload xs).length = size := by word
  have ha := s.align
  have hlen := hsize (payload xs)
  have hy : snapshotRespDecodeC (snapshotRespEnc y) = some y :=
    (snapshotChunk_wire cid mid term leader (W64 0) (digest (payload xs)) ver
      (by omega) hv (by omega)).2
  refine ⟨?_, ?_, ?_⟩
  · have hx := s.wire
    unfold delivered at hx ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, hx, hy]
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact s.version _ hz
    obtain rfl := List.mem_singleton.mp hz
    rfl
  · have hp : payload (xs ++ [y]) = payload xs ++ digest (payload xs) := by
      simp [payload, y, frame]
    rw [hp]
    have hm : (payload xs ++ digest (payload xs)).length - 32 = (payload xs).length := by
      rw [List.length_append, hlen]; omega
    constructor
    · rw [List.length_append, hlen]; word
    · rw [List.length_append, hlen]; omega
    · rw [hm, List.take_left]
      exact s.exactAtEnd (by omega)
    · rw [hm, List.take_left, List.drop_left]

/-- Before the trailer the client can write any decoded data frame without
knowing the rest of the database. Even the last such frame leaves 32 bytes
outstanding on the client pipe. -/
theorem Sent.data_offer {D : Data} {T size : Nat} {ver : List w8} {total sent : w64}
    {xs : List SnapshotRespC} {y : SnapshotRespC} (s : Sent D T size ver total sent (xs ++ [y]))
    (digest : List w8 → List w8) :
    io.PipeExact.offered (size + 32) (RestoreInput D T digest) (payload xs ++ y.blob) := by
  have h := s.bound
  rw [show payload (xs ++ [y]) = payload xs ++ y.blob by simp [payload]] at h
  exact ⟨by omega, by intro; omega⟩

/-- At successful stream completion, dispense with both the decoder and
the server's frame list. This is the promise passed to the client pipe on
the final save, with exactly the concatenation of the received Blobs. -/
theorem Sent.complete_offer {D : Data} {T size : Nat} {ver : List w8} {total sent : w64}
    {xs : List SnapshotRespC} (s : Sent D T size ver total sent xs)
    (hdone : sint.Z (total - sent) ≤ 0)
    (cid mid term leader : w64) (digest : List w8 → List w8)
    (hsize : ∀ bs, (digest bs).length = 32)
    (hv : models_lab.pbcodec.utf8Valid ver = true)
    (hfit : 72 + 32 * 1024 + EtcdPb.lenSize ver < 2 ^ 63)
    (received : List SnapshotRespC) (last : SnapshotRespC)
    (hr : delivered (xs ++ [frame cid mid term leader (W64 0) (digest (payload xs)) ver]) =
      (received ++ [last]).map some) :
    (payload received ++ last.blob).length = size + 32 ∧
      io.PipeExact.offered (size + 32) (RestoreInput D T digest) (payload received ++ last.blob) := by
  obtain ⟨hw, -, hi⟩ := s.finish hdone cid mid term leader digest hsize hv hfit
  have eq := congrArg (List.filterMap id) (hw.symm.trans hr)
  simp only [List.filterMap_map, Function.id_comp, List.filterMap_some] at eq
  have ht := s.measured
  have hc := s.count
  have hb := s.bound
  have he : (payload xs).length = size := by word
  rw [← show payload (received ++ [last]) = payload received ++ last.blob by simp [payload], ← eq]
  have hl : (payload (xs ++ [frame cid mid term leader (W64 0) (digest (payload xs)) ver])).length =
      size + 32 := by
    rw [show payload (xs ++ [frame cid mid term leader (W64 0) (digest (payload xs)) ver]) =
      payload xs ++ digest (payload xs) by simp [payload, frame], List.length_append, hsize, he]
  exact ⟨hl, Nat.le_of_eq hl, fun _ => hi⟩
