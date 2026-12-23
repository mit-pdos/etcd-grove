/- The completed restore writes a single WAL segment. Relate its exact
preallocated image to the WAL decoder and the reader's pending-entry loop. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreFinalizeLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncFoldPend
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutRen
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateLay
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateJ
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.VsePure
public import Proof.go_etcd_io.etcd.server.v3.storage.WalReadAllPost

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open WalFs WalEnc go_etcd_io.raft.v3

variable [GooseExts]

/-- The history after the initial metadata and index-zero snapshot. -/
def finalHistory (id : w64) (ctx : List w8) : WalHist :=
  [.save (firstHardState id) [walEntW (firstEntry id ctx)], .snap (finalSnapshot id) false]

def finalRecords (id cid : w64) (ctx : List w8) : List WalRec :=
  recsOf walCodec walSrvMr (walMetaEnc id cid) (finalHistory id ctx)

def finalImage (id cid : w64) (ctx : List w8) : List w8 :=
  finalBytes id cid ctx ++ List.replicate (64000000 - (finalBytes id cid ctx).length) (0 : w8)

theorem finalBytes_frames (id cid : w64) (ctx : List w8) :
    finalBytes id cid ctx = recFrames walCodec (finalRecords id cid ctx) := by
  unfold finalBytes firstBytes firstCrc savedBytes savedCrc headerCrc entryFrame stateFrame
  rw [createStream_frames walSrvMr _ walSrvMr_createOk]
  unfold snapFrame
  rw [walSrvMr_createOk.2]
  simp only [finalRecords, recsOf, hdrDs, finalHistory, List.flatMap_cons, List.flatMap_nil,
    opDs, List.map_cons, List.map_nil, List.cons_ne_nil, false_and, ↓reduceIte, List.cons_append,
    List.nil_append, chainRecs, recFrames_cons, recFrames_nil, List.append_nil, List.append_assoc]
  rfl

theorem finalRecords_crc (id cid : w64) (ctx : List w8) :
    WalEnc.chainEnd walCodec 0#32 (finalRecords id cid ctx) = finalCrc id cid ctx := by
  unfold finalRecords recsOf finalCrc firstCrc headerCrc savedCrc
  rw [chainEnd_chainRecs, walSrvMr_createOk.2]
  rfl

/-- The write offset is aligned to eight bytes. The zero suffix left by
preallocation thus contains a complete end marker. -/
theorem finalBytes_tail (id cid : w64) (ctx : List w8) (hctx : ctx ≠ [])
    (hlen : ctx.length ≤ 2 ^ 20) :
    8 ≤ 64000000 - (finalBytes id cid ctx).length := by
  have hroom : (finalBytes id cid ctx).length < 64000000 :=
    finalSnapshot_room id _ _ (firstBytes_room id cid ctx hctx hlen)
  have halign := recFrames_mod8 walCodec (finalRecords id cid ctx)
  rw [← finalBytes_frames] at halign
  omega

theorem finalImage_decode (id cid : w64) (ctx : List w8) (hctx : ctx ≠ [])
    (hlen : ctx.length ≤ 2 ^ 20) :
    walDecodeFiles walCodec [finalImage id cid ctx] 0#32 =
      ⟨finalRecords id cid ctx, .eof, (finalBytes id cid ctx).length, finalCrc id cid ctx⟩ := by
  have hz := finalBytes_tail id cid ctx hctx hlen
  have hfit : RecsFit walCodec (finalRecords id cid ctx) := by
    apply recsFit_of_frames
    rw [← finalBytes_frames]; omega
  have hch : ChainOk walCodec 0#32 (finalRecords id cid ctx) := by
    apply chainOk_chainRecs walCodec_ok
    intro p hp
    simp [hdrDs, finalHistory, opDs] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [crcType, metadataType, snapshotType,
      entryType, stateType]
  unfold finalImage
  rw [walDecodeFiles, finalBytes_frames, ← finalRecords_crc]
  rw [finalBytes_frames] at hz
  exact walDecodeFrom_segFile walCodec_ok true hfit hch (Or.inr hz)


private theorem fold_records (id cid : w64) (ctx : List w8) (fromSnap write : Bool) :
    readAllFoldP walSrvU (if fromSnap then (W64 1, W64 1) else (W64 0, W64 0)) write
        (finalRecords id cid ctx) .eof =
      .ok (walMetaEnc id cid, firstHardState id,
        if fromSnap then [] else [walEntW (firstEntry id ctx)]) := by
  unfold readAllFoldP finalRecords recsOf
  rw [chainRecs_map]
  simp only [hdrDs, finalHistory, List.flatMap_cons, List.flatMap_nil, opDs, List.map_cons, List.map_nil,
    List.cons_ne_nil, false_and, ↓reduceIte, List.cons_append, List.nil_append]
  simp only [List.foldlM_cons, List.foldlM_nil, raStepP, raStep,
    walSrvU_ok.entry, walSrvU_ok.state, walSrvU_ok.snap0, walSrvU_ok.snap]
  cases fromSnap <;> cases write <;> rfl


/-- Selection considers both snapshot records. The state committed at
index one makes the new voter's snapshot the newest valid one. -/
theorem finalImage_validSnapshots (id cid : w64) (ctx : List w8) (hctx : ctx ≠ [])
    (hlen : ctx.length ≤ 2 ^ 20) :
    let d := walDecodeFiles walCodec [finalImage id cid ctx] 0#32
    let snaps := vseOut walSrvU (d.recs.map (fun r => (r.typ, r.data)))
    snaps = [(W64 0, W64 0), (W64 1, W64 1)] ∧ walNewestPair snaps = some (W64 1, W64 1) := by
  rw [finalImage_decode id cid ctx hctx hlen]
  dsimp only
  suffices h : vseOut walSrvU ((finalRecords id cid ctx).map (fun r => (r.typ, r.data))) =
      [(W64 0, W64 0), (W64 1, W64 1)] by rw [h]; exact ⟨rfl, rfl⟩
  unfold finalRecords recsOf
  rw [chainRecs_map]
  simp only [hdrDs, finalHistory, List.flatMap_cons, List.flatMap_nil, opDs, List.map_cons, List.map_nil,
    List.cons_ne_nil, false_and, ↓reduceIte, List.cons_append, List.nil_append, vseOut, vseColl, vseHs,
    List.foldl_cons, List.foldl_nil, vseCollStep, vseHsStep, walSrvU_ok.state, walSrvU_ok.snap0, walSrvU_ok.snap]
  rfl

/-- Starting with the selected snapshot recovers the hard state, with no
entry above the snapshot's index. Reading from zero exposes the AddNode
entry as well. Both traversals stop at the same zero word. -/
theorem finalImage_readAll (id cid : w64) (ctx : List w8) (hctx : ctx ≠ [])
    (hlen : ctx.length ≤ 2 ^ 20) (write : Bool) :
    let d := walDecodeFiles walCodec [finalImage id cid ctx] 0#32
    readAllFoldP walSrvU (W64 1, W64 1) write d.recs d.stop =
      .ok (walMetaEnc id cid, firstHardState id, []) ∧
    readAllFoldP walSrvU (W64 0, W64 0) write d.recs d.stop =
      .ok (walMetaEnc id cid, firstHardState id, [walEntW (firstEntry id ctx)]) := by
  rw [finalImage_decode id cid ctx hctx hlen]
  exact ⟨fold_records id cid ctx true write, fold_records id cid ctx false write⟩

/-- The complete snapshot protobuf, including the voter list, round-trips.
The WAL's snapshot selector uses just its index and term. -/
theorem finalSnapshot_roundtrip (id : w64) :
    snapDecode (walSrvMr.encSnap (finalSnapshot id) false) = some (finalSnapshot id) := by
  change snapDecode (snapEnc (walSnapCanon (finalSnapshot id) false)) = _
  have hs : walSnapSize (walSnapCanon (finalSnapshot id) false) < 2 ^ 63 := by
    change (walRaftMr.encSnap (finalSnapshot id) false).length < _
    have := finalSnapshot_size id
    omega
  rw [snapEncC_ok _ (walSnapCanon_levels _ _) hs, walSnapCanon_model]

theorem firstEntry_unwrap (id : w64) (ctx : List w8) (hctx : ctx ≠ [])
    (hlen : ctx.length ≤ 2 ^ 20) :
    walEntUnwrap (walEntW (firstEntry id ctx)) = (firstEntry id ctx).model ∧
    ccDecodeV1 (walEntUnwrap (walEntW (firstEntry id ctx))).Data' = some ⟨W32 0, id, ctx, W64 0⟩ := by
  have := (firstEntry_size id ctx hctx hlen).2
  rw [walEntUnwrap_W (c := firstEntry id ctx) (ufWire_nil _) (by omega)]
  exact ⟨rfl, (firstEntry_wire id ctx hctx hlen).2.2⟩

/-- The resulting history meets the storage-level postcondition for
ReadAll at the newest snapshot, with the selected segment starting at zero. -/
theorem finalHistory_readAllOk (id : w64) (ctx : List w8) :
    walReadAllOk (finalHistory id ctx) 0 (W64 1, W64 1)
      ⟨firstHardState id, some ⟨[], finalSnapshot id⟩, ⟨W64 1, W64 1⟩, []⟩ := by
  exact ⟨0, Nat.le_refl 0, Nat.zero_le _, rfl, rfl⟩


open Fs

/-- Both history operations have been synced and the WAL has been published. -/
def finalDur (id cid : w64) (ctx : List w8) : WalDur :=
  { walDurFresh (walMetaEnc id cid) with
    H := (finalHistory id ctx).map WalOpG.toRaw,
    m := 2, named := true }

theorem finalDur_history (id cid : w64) (ctx : List w8) :
    histM (finalDur id cid ctx) = finalHistory id ctx := by
  rfl

theorem finalDur_stream (id cid : w64) (ctx : List w8) :
    segStream walCodec walSrvMr (finalDur id cid ctx) [] 0 = finalBytes id cid ctx := by
  rw [finalBytes_frames]
  rfl

private theorem durableByte {bs : List ByteG} {out : List w8} {n : Nat}
    (hb : bs = (out ++ List.replicate (n - out.length) (0 : w8)).map durB)
    (b : Nat) (x : ByteG) (hx : bs[b]? = some x) :
    ByteOk (out.getD b 0) ((List.replicate bs.length (0 : w8)).getD b 0)
      (decide (b < out.length)) (decide (b < out.length)) (decide (b < out.length)) x := by
  have h := (List.getElem?_eq_some_iff.1 hx).1
  have he := (List.getElem?_eq_some_iff.1 hx).2
  rw [← he, List.getElem_of_eq hb h, List.getElem_map]
  by_cases hlt : b < out.length
  · rw [List.getElem_append_left hlt]
    simp [ByteOk, hlt, List.getD_eq_getElem?_getD]
  · rw [List.getElem_append_right (by omega), List.getElem_replicate]
    have hz : (List.replicate bs.length (0 : w8)).getD b 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, h]
    rw [hz]
    exact byteOk_durB (by simp [hlt]) (by simp [hlt])

/-- The same inode and bytes as the offline close also meet the WAL's
static layout condition. The directory premise only counts WAL files,
so a temporary file left by the pipeline is harmless. -/
theorem finalLay_abs (id cid : w64) (ctx : List w8) (hctx : ctx ≠ []) (hlen : ctx.length ≤ 2 ^ 20)
    (jr : Ino) (nm : GoString) (J i : Ino) (m : OsMeta) (ys : List ByteG) (ents : Ents)
    (hsize : m.size = 64000000) (hcut : m.cut = none)
    (hys : ys.map Prod.fst = finalImage id cid ctx) (hents : walInos ents = [i]) :
    let g := createSeg i m ys
    let lay := createLay jr nm J g (finalBytes id cid ctx).length
    TailExact lay ∧ WalAbsD walCodec walSrvMr (finalDur id cid ctx) lay ents := by
  intro g lay
  have hz := finalBytes_tail id cid ctx hctx hlen
  have hpos : 0 < (finalBytes id cid ctx).length := by
    unfold finalBytes snapFrame
    rw [List.length_append, frame_length]
    omega
  have hbs : g.bs = (finalImage id cid ctx).map durB := by
    rw [← hys, List.map_map]; rfl
  have hlenG : g.bs.length = 64000000 := by
    rw [hbs, List.length_map, finalImage, List.length_append, List.length_replicate]
    omega
  have hex : SegExact g := ⟨hsize.trans hlenG.symm, hsize.trans hlenG.symm⟩
  have hS := finalDur_stream id cid ctx
  have hlast : ∀ g', lay.segs.getLast? = some g' → g = g' := by
    intro g' hg
    exact Option.some.inj hg
  refine ⟨fun g' hg => (hlast g' hg) ▸ hex, ?_⟩
  refine
    { names := by simp [lay, createLay, hents, g, createSeg]
      cuts := by simp [lay, createLay]
      cut := ⟨rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
      nameBound := ?_
      metas := ?_
      intact := fun k _ hk => by simp [lay, createLay] at hk
      last := ?_
      synced := ?_
      lastSynced := Nat.zero_le _
      fit := ?_
      tailStop := ?_
      nonempty := List.cons_ne_nil _ _
      cutPos := fun _ hb => by cases hb
      seqName := ?_
      tgtPre := fun _ y hy => by simp [lay, createLay] at hy
      nameZero := fun _ _ hk => by cases Option.some.inj hk; exact ⟨0, rfl⟩ }
  · intro k g' hk
    cases k with
    | zero =>
      obtain rfl : g = g' := Option.some.inj hk
      exact ⟨0, 0, rfl, by decide, fun h => absurd h (Nat.lt_irrefl 0)⟩
    | succ k => simp [lay, createLay] at hk
  · intro g' hg
    obtain rfl : g = g' := (List.mem_singleton.1 hg).symm
    exact ⟨hsize.trans hlenG.symm, hcut, Nat.le_of_eq hex.1, Nat.le_of_eq hex.2.symm, Or.inr hex⟩
  · intro g' hg
    obtain rfl := hlast g' hg
    refine ⟨fun _ => ?_, fun h => absurd hex h⟩
    simp only [TailLast, lay, createLay, List.length_nil, List.length_replicate, hS]
    refine ⟨Nat.le_refl _, Nat.le_refl _, by simp, by omega, durableByte (n := 64000000) hbs,
      Nat.zero_le _, by simp, fun _ b _ hb => by simp [List.getD_eq_getElem?_getD, hb]⟩
  · exact ⟨Nat.le_refl 2, Nat.le_of_eq (congrArg List.length hS)⟩
  · apply recsFit_of_frames
    change (recFrames walCodec (finalRecords id cid ctx)).length < _
    rw [← finalBytes_frames]; omega
  · intro h
    exact absurd (h.trans (congrArg List.length hS)) (Nat.ne_of_lt hpos)
  · intro k g' hk
    cases k with
    | zero =>
      obtain rfl : g = g' := Option.some.inj hk
      exact ⟨0, rfl⟩
    | succ k => simp [lay, createLay] at hk

/-- The pipeline can still have a temporary file. Only segment names
participate in the reader's directory scan. -/
theorem finalWalInos (ents : Ents) (i : Ino)
    (hfirst : ents !! walFileName 0 0 = some (.file i))
    (hrest : ∀ b, b ≠ walFileName 0 0 → b ≠ pipeTmp 0 → ents !! b = none) :
    walInos ents = [i] := by
  have h : walInos ents = walInos (<[walFileName 0 0 := Node.file i]> (∅ : Ents)) := by
    apply walInos_congr
    intro b hb
    by_cases he : b = walFileName 0 0
    · subst b; simp [hfirst]
    have ht : b ≠ pipeTmp 0 := by rintro rfl; exact absurd hb (by decide)
    rw [hrest b he ht, GMap.lookup_insert_ne _ _ (Ne.symm he), GMap.lookup_empty]
  have h0 : walInos (∅ : Ents) = [] := List.eq_nil_iff_forall_not_mem.2 (fun j hj => by
    obtain ⟨b, -, hb⟩ := walInos_mem hj; simp at hb)
  rw [h, walInos_insert_last (walNameP_walFileName 0 0) (by rfl) (fun _ _ _ he => by simp at he), h0]
  rfl

end Perennial.EtcdGrove.restore
