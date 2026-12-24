/- Relate the checksum removal in copyAndVerifyDB to bbolt.Open and
the offline Key-bucket comparison across a restore without revision bump. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotTransferLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBktsFresh
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.TrkModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RestModel
public import Proof.os.SeekTruncateNELinked
public import Proof.io.CopyDefs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Fs _root_.Perennial.go_etcd_io.etcd.server.v3.storage

variable [GooseExts]

namespace Restore

/-- The ordered raw key/value records read by the offline comparison.
A missing bucket is distinct from a present bucket with zero entries. -/
def history (D : Data) : Option (List Ent) := (D.lookup schema.keyName).map bktEnts

/-- Each callback of TrimMembershipFromBackend removes its visited key.
The frame result is independent of visitation order and completeness. -/
def trim (D : Data) (n : GoString) (keys : List GoString) : Data :=
  keys.foldl (fun d k => apply.bkDel d n k) D

def saveMembers (D : Data) (peers : List apply.MemberM) : Data :=
  peers.foldl (fun d m =>
    apply.bkPut d go!"members" (apply.memberKey m.id) (apply.memberEnc m)) D

def membership (D : Data) (old removed : List GoString) (peers : List apply.MemberM) : Data :=
  saveMembers (schema.withMemBkts
    (trim (trim D go!"members" old) go!"members_removed" removed)) peers

/-- The fresh WAL's commit index is the number of peer entries and its term is one. -/
def rewritten (D : Data) (old removed : List GoString) (peers : List apply.MemberM) : Data :=
  let db := membership D old removed peers
  let commit := W64 (peers.length : Int)
  if commit = W64 0 then db else
    apply.bkPut (apply.bkPut db schema.metaName schema.ciKeyBytes (u64Be commit))
      schema.metaName schema.termKeyBytes (u64Be (W64 1))

variable (D : Data) (old removed : List GoString) (peers : List apply.MemberM)

omit [GooseExts] in
private theorem trim_lookup (b n : GoString) (keys : List GoString) (hn : n ≠ b) :
    (trim D b keys).lookup n = D.lookup n := by
  induction keys generalizing D with
  | nil => rfl
  | cons k keys ih =>
    rw [show trim D b (k :: keys) = trim (apply.bkDel D b k) b keys from rfl, ih]
    simp [apply.bkDel, GMap.lookup_insert_eq_iff, Ne.symm hn]

private theorem saveMembers_lookup (n : GoString) (hn : n ≠ go!"members") :
    (saveMembers D peers).lookup n = D.lookup n := by
  induction peers generalizing D with
  | nil => rfl
  | cons m peers ih =>
    rw [show saveMembers D (m :: peers) = saveMembers
        (apply.bkPut D go!"members" (apply.memberKey m.id) (apply.memberEnc m)) peers from rfl, ih]
    simp [apply.bkPut, GMap.lookup_insert_eq_iff, Ne.symm hn]

private theorem membership_lookup (n : GoString) (ha : n ≠ go!"members")
    (hb : n ≠ go!"members_removed") (hc : n ≠ go!"cluster") :
    (membership D old removed peers).lookup n = D.lookup n := by
  unfold membership
  rw [saveMembers_lookup _ _ _ ha, schema.withMemBkts_lookup,
    ite_eq_right (by simp [ha, hb, hc]), trim_lookup _ _ _ _ hb, trim_lookup _ _ _ _ ha]

theorem bucket (n : GoString) (ha : n ≠ go!"members") (hb : n ≠ go!"members_removed")
    (hc : n ≠ go!"cluster") (hd : n ≠ schema.metaName) :
    (rewritten D old removed peers).lookup n = D.lookup n := by
  have h := membership_lookup D old removed peers n ha hb hc
  simp only [rewritten]
  split <;> simp [apply.bkPut, GMap.lookup_insert_eq_iff, Ne.symm hd, h]

omit [GooseExts] in
private theorem get_put (S : Data) (n k v n' k' : GoString) :
    dget (apply.bkPut S n k v) n' k' =
      if n = n' ∧ k = k' then some v else dget S n' k' :=
  dget_put S n k v n' k'

theorem otherMeta (k : GoString) (hi : k ≠ schema.ciKeyBytes) (ht : k ≠ schema.termKeyBytes) :
    dget (rewritten D old removed peers) schema.metaName k = dget D schema.metaName k := by
  have h := membership_lookup D old removed peers schema.metaName
    (by decide) (by decide) (by decide)
  simp only [rewritten]
  split
  · simp [dget, h]
  · simp [get_put, Ne.symm hi, Ne.symm ht]; simp [dget, h]

theorem index (hne : peers ≠ []) (hfit : peers.length < 2 ^ 64) :
    metaIs (rewritten D old removed peers) (W64 (peers.length : Int), W64 1) := by
  have hp : 0 < peers.length := by cases peers <;> simp_all
  have h : W64 (peers.length : Int) ≠ W64 0 := by word
  have htc : schema.termKeyBytes ≠ schema.ciKeyBytes := by decide
  simp only [metaIs, rewritten, encMeta, ite_eq_right h]
  simp [get_put, htc]

theorem history_eq : history (rewritten D old removed peers) = history D := by
  unfold history
  rw [bucket D old removed peers schema.keyName (by decide) (by decide) (by decide) (by decide)]

theorem mvccImage [GooseInterp] {GF : BundledGFunctors} [GooseGlobalGS HasLC.hasLC GF]
    {L : mvcc.Log} {c : Int} {u : Bool} :
    mvcc.api.mvccImage (GF := GF) D L c u ⊢ mvcc.api.mvccImage (rewritten D old removed peers) L c u := by
  apply mvcc.api.mvccImage_congr
  · intro k
    unfold dget
    rw [bucket D old removed peers schema.keyName (by decide) (by decide) (by decide) (by decide)]
  · exact (otherMeta D old removed peers _ (by decide) (by decide)).symm
  · exact (otherMeta D old removed peers _ (by decide) (by decide)).symm

end Restore

section copied
variable [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {D : Data} {T : Nat} {digest : List w8 → List w8} {file : List w8}

/-- Full unmapped file contents, available to hash before opening bbolt. -/
def copiedImage (i : Ino) (bs : List w8) : IProp GF :=
  iprop(∃ (m : OsMeta) (xs : List ByteG),
    ⌜m.maps = ∅ ∧ m.size = xs.length ∧ xs.map Prod.fst = bs⌝ ∗
    osMeta i (DFrac.own 1) m ∗ osBytes i 0 (DFrac.own 1) xs)

theorem RestoreInput.fileHoldsM (s : RestoreInput D T digest file) (i : Ino)
    (hfit : file.length - 32 ≤ bbolt.boltMaxMapSize) :
    copiedImage (GF := GF) i (file.take (file.length - 32)) ∗ ⧖ T ⊢ bbolt.fileHoldsM i D := by
  unfold copiedImage
  iintro ⟨⟨%m, %xs, %h, Hm, Hb⟩, HT⟩
  obtain ⟨hm, hs, he⟩ := h
  have hl := congrArg List.length he
  simp only [List.length_map, List.length_take] at hl
  ihave Hr := bbolt.boltImageRcpt_of_le (GF := GF) (xs.map Prod.fst) T
    (by rw [he]; exact s.imageAfterTruncate.2) $$ HT
  iapply bbolt.fileHoldsM_of_image i m xs D hm hs
    (by rw [he]; exact s.imageAfterTruncate.1) (by omega)
  iframe Hm Hb Hr

/-- The checksum branch of copyAndVerifyDB, given an exact copy of the stream
in an unmapped destination file and the signed end offset. -/
theorem RestoreInput.wp_truncate [os.Assumptions] [go.BasicIntoValInj] (s : RestoreInput D T digest file)
    (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (off : w64) (dq : DFrac) (d : OsFd)
    (hfd : 0 ≤ fd.toInt) (hwr : d.writable = true) (hoff : sint.Z off = file.length) (hne : FsNoErr) :
    {{ osInv (GF := GF) ∗ os.ownFile f fd name dqf ∗ osFd fd dq d ∗ copiedImage d.ino file }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Truncate")) (Val #(off - W64 32)))
    {{ (err : GoInterface), RET #err; os.ownFile f fd name dqf ∗ osFd fd dq d ∗
      fmtErrorOkOrNil err ∗ ⌜err = interface.nil⌝ ∗
        copiedImage d.ino (file.take (file.length - 32)) }} := by
  have h32 : 32 ≤ file.length := by have := s.hasChecksum; omega
  have hnonneg : 0 ≤ (off - W64 32).toInt := by word
  have hnat : (off - W64 32).toNat = file.length - 32 := by word
  unfold copiedImage
  iintro %Φ ⟨#Hinv, Hf, Hfd, %m, %xs, %h, Hm, Hb⟩ HΦ
  obtain ⟨hm, hs, he⟩ := h
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  let n := file.length - 32
  have hle : n ≤ xs.length := by unfold n; omega
  have hleft : (xs.take n).length = n := by simp [hle]
  have htail : (xs.drop n).length = m.size - (off - W64 32).toNat := by
    rw [List.length_drop, hs, hnat]
  icases (io.osBytes_append d.ino 0 (DFrac.own 1) (xs.take n) (xs.drop n)).1 $$ [Hb]
      with ⟨Hleft, Htail⟩
  · rw [List.take_append_drop]; iexact Hb
  iapply Fs.wp_osMeta_size _ _ rfl d.ino _ m $$ Hm
  iintro %hmax Hm
  wp_apply os.File.Truncate.wp_proofNE f fd name dqf (off - W64 32) dq d m (xs.drop n)
    hfd hwr hnonneg htail hne.on (by omega) $$ [Hf Hfd Hm Htail] as %err ⟨Hf, Hfd, %herr, Hd⟩
  · rw [show min m.size (off - W64 32).toNat = 0 + (xs.take n).length by
      rw [hleft, Nat.zero_add, hnat, hs, Nat.min_eq_right hle]]
    iframe Hinv Hf Hfd Hm Htail
    iapply EtcdGrove.mcellsAny_empty (GF := GF) _ hm
  subst err
  iapply HΦ
  ihave #Herr := (EtcdGrove.fmtErrorOkOrNil_nil (GF := GF))
  iframe Hf Hfd Herr
  isplitr
  · ipureintro; rfl
  iunfold os.ftDone at Hd
  icases Hd with ⟨%zs, -, Hm, -, -⟩
  iexists rsPost true m (off - W64 32).toNat (off - W64 32).toNat, xs.take n
  iframe Hm Hleft
  ipureintro
  refine ⟨?_, ?_, by rw [List.map_take, he]⟩
  · simp [rsPost, OsMeta.announce, OsMeta.touch]; split <;> (try split) <;> exact hm
  · rw [hleft]; exact hnat

end copied
end Perennial.EtcdGrove.backend.SnapshotPipe
