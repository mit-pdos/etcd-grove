/- A published restore segment and its single-file WAL layout. The two
directory syncs cover the parent binding and the WAL file. Keep the
pipeline name separate since its cleanup can be newer than either sync. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.v3Manager__saveWALAndSnapLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreReadbackLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllFiles

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open WalFs WalEnc Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts]

def namedSegment (i : Ino) (m : OsMeta) (id cid : w64) (ctx : List w8) : SegG :=
  ⟨walFileName 0 0, i, m.synced, (finalImage id cid ctx).map durB⟩

@[simp] theorem namedSegment_image (i : Ino) (m : OsMeta) (id cid : w64) (ctx : List w8) :
    segImg (namedSegment i m id cid ctx) = finalImage id cid ctx := by
  simp [segImg, namedSegment, List.map_map, Function.comp_def]

/-- One durable file, viewed through the layout used by WAL recovery. -/
def namedLayout (jp : Ino) (name : GoString) (J i : Ino) (m : OsMeta) (id cid : w64)
    (ctx : List w8) : WalLay :=
  createLay jp name J (namedSegment i m id cid ctx) (finalBytes id cid ctx).length

theorem namedLayout_images (jp : Ino) (name : GoString) (J i : Ino) (m : OsMeta) (id cid : w64)
    (ctx : List w8) :
    (namedLayout jp name J i m id cid ctx).segs.map segImg = [finalImage id cid ctx] := by
  simp [namedLayout, createLay]

/-- Reading the files of the published layout from the newest snapshot
recovers the new cluster metadata and the committed hard state. -/
theorem namedLayout_read (jp : Ino) (name : GoString) (J i : Ino) (m : OsMeta) (id cid : w64)
    (ctx : List w8) (hctx : ctx ≠ []) (hlen : ctx.length ≤ 2 ^ 20) (write : Bool) :
    let d := walDecodeFiles walCodec ((namedLayout jp name J i m id cid ctx).segs.map segImg) 0#32
    walNewestPair (vseOut walSrvU (d.recs.map (fun r => (r.typ, r.data)))) = some (W64 1, W64 1) ∧
    readAllFoldP walSrvU (W64 1, W64 1) write d.recs d.stop =
      .ok (walMetaEnc id cid, firstHardState id, []) := by
  rw [namedLayout_images]
  exact ⟨(finalImage_validSnapshots id cid ctx hctx hlen).2,
    (finalImage_readAll id cid ctx hctx hlen write).1⟩

omit [GooseExts] in
private theorem onlySegment (J : Ino) (h hF hR : NamesH) (i : Ino)
    (hFcur : hF.cur !! walFileName 0 0 = some (.file i)) (hRcur : hR.cur = ∅)
    (hfile : h.restrict J (.only [walFileName 0 0]) = hF.restrict J (.only [walFileName 0 0]))
    (hrest : let N := ((NameSet.except []).diff [walFileName 0 0]).diff [pipeTmp 0]
             h.restrict J N = hR.restrict J N)
    (hr : restrictN (.except [pipeTmp 0]) h.cur = h.cur) :
    h.cur = <[walFileName 0 0 := Node.file i]> (∅ : Ents) := by
  apply GMap.ext
  intro b
  by_cases hf : b = walFileName 0 0
  · subst b
    have he := congrArg (fun t : NamesH => t.cur !! walFileName 0 0) hfile
    simp only [NamesH.restrict] at he
    rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), restrictN_lookup _ _ _ (by simp [NameSet.Mem]),
      hFcur] at he
    simpa using he
  rw [GMap.lookup_insert_ne _ _ (Ne.symm hf), GMap.lookup_empty]
  by_cases ht : b = pipeTmp 0
  · rw [← hr, restrictN_lookup_not _ _ _ (by simp [NameSet.Mem, ht])]
  have he := congrArg (fun t : NamesH => t.cur !! b) hrest
  have hb : (((NameSet.except []).diff [walFileName 0 0]).diff [pipeTmp 0]).Mem b := by
    simp [NameSet.diff, NameSet.Mem, hf, ht]
  simp only [NamesH.restrict] at he
  rw [restrictN_lookup _ _ _ hb, restrictN_lookup _ _ _ hb, hRcur, GMap.lookup_empty] at he
  exact he

variable [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

omit [go.Semantics] in
private theorem offlineNames_merge (R : Roots) (J i : Ino) :
    osSharedInv (GF := GF) R -∗ offlineNames J i ={⊤}=∗
      ∃ h : NamesH, osNames J (.except [pipeTmp 0]) (DFrac.own 1) h ∗ osCommitLb h.next ∗
        ⌜h.cur = <[walFileName 0 0 := Node.file i]> (∅ : Ents)⌝ := by
  iintro #Hsi Hnames
  iunfold offlineNames at Hnames
  icases Hnames with ⟨%hF, %hR, HF, #Hcf, %hFcur, HR, #Hcr, %hRcur⟩
  have hN : ∀ b, (NameSet.except [pipeTmp 0]).Mem b ↔ (NameSet.only [walFileName 0 0]).Mem b ∨
      (((NameSet.except []).diff [walFileName 0 0]).diff [pipeTmp 0]).Mem b := by
    intro b
    have hne : walFileName 0 0 ≠ pipeTmp 0 := by decide
    by_cases h : b = walFileName 0 0
    · subst b; simp [NameSet.Mem, hne]
    · simp [NameSet.diff, NameSet.Mem, h]
  imod osNames_merge R J _ _ _ hF hR hN CoPset.subseteq_top $$ Hsi HF HR with ⟨%h, H, %hm⟩
  imod osNames_restrictCur R J _ _ h CoPset.subseteq_top $$ Hsi H with ⟨H, %hr⟩
  imodintro
  iexists h
  iframe H
  isplitr
  · rw [hm.2.2]
    rcases Nat.le_total hF.next hR.next with hle | hle
    · rw [Nat.max_eq_right hle]; iexact Hcr
    · rw [Nat.max_eq_left hle]; iexact Hcf
  ipureintro
  exact onlySegment J h hF hR i hFcur hRcur hm.1 hm.2.1 hr

/-- The child named by the parent contains one WAL file. The committed
name, the owned bytes and the recovery layout all refer to the same inode. -/
def namedWal (R : Roots) (parent name : GoString) (jp : Ino) (qp : Qp)
    (id cid : w64) (ctx : List w8) : IProp GF :=
  iprop(osPathS R parent (DFrac.own qp) jp ∗
    ∃ (J i : Ino) (hB hT h0 hJ : NamesH) (m : OsMeta),
      osNames jp (.only [name]) (DFrac.own 1) hB ∗ osCommitLb hB.next ∗
      osNames jp (.only [tmpName name]) (DFrac.own 1) hT ∗
      osNames J (.only [pipeTmp 0]) (DFrac.own 1) h0 ∗
      osNames J (.except [pipeTmp 0]) (DFrac.own 1) hJ ∗ osCommitLb hJ.next ∗
      ⌜hB.cur !! name = some (.dir J) ∧ hT.cur !! tmpName name = none ∧
        h0.cur !! pipeTmp 0 = none ∧ hJ.cur = <[walFileName 0 0 := Node.file i]> (∅ : Ents)⌝ ∗
      osMeta i (DFrac.own 1) m.synced ∗
      osBytes i 0 (DFrac.own 1) ((finalImage id cid ctx).map durB) ∗
      ⌜m.size = 64000000 ∧ m.maps = ∅ ∧ m.cut = none ∧ m.lo ≤ m.size ∧ ZeroPg m ∧
        TailExact (namedLayout jp name J i m id cid ctx) ∧
        WalAbsD walCodec walSrvMr (finalDur id cid ctx) (namedLayout jp name J i m id cid ctx) hJ.cur⌝)

theorem restoredWal_named (R : Roots) (parent name : GoString) (jp : Ino) (qp : Qp)
    (id cid : w64) (ctx : List w8) (hctx : ctx ≠ []) (hlen : ctx.length ≤ 2 ^ 20) :
    osSharedInv (GF := GF) R -∗ restoredWal R parent name jp qp (finalBytes id cid ctx) ={⊤}=∗
      osCallPerm (callKey R parent) 1 ∗ namedWal R parent name jp qp id cid ctx := by
  iintro #Hsi Hwal
  iunfold restoredWal at Hwal
  icases Hwal with ⟨Hp, Hperm, %J, %i, %hB, %hT, %h0, %x, HB, HT, H0, #Hcm, %hdir, Hns, Hfile⟩
  obtain ⟨hb, hnext, ht, h0abs⟩ := hdir
  ihave #Hcb := osCommitLb_le hB.next hnext $$ Hcm
  imod offlineNames_merge R J i $$ Hsi Hns with ⟨%hJ, HJ, #Hcj, %hj⟩
  iunfold durableOffline at Hfile
  icases Hfile with ⟨%m, %ys, %hfile, Hm, Hbytes⟩
  obtain ⟨hs, hmaps, hcut, hlo, -, -, hy, hzero⟩ := hfile
  have hys : ys.map Prod.fst = finalImage id cid ctx := hy
  have he : ys.map (fun y => durB y.1) = (finalImage id cid ctx).map durB := by
    rw [← hys, List.map_map]; rfl
  have hin : walInos hJ.cur = [i] := by
    apply finalWalInos
    · simp [hj]
    · intro b hne _; rw [hj, GMap.lookup_insert_ne _ _ (Ne.symm hne), GMap.lookup_empty]
  have hl := finalLay_abs id cid ctx hctx hlen jp name J i m ys hJ.cur hs hcut hys hin
  have hseg : createSeg i m ys = namedSegment i m id cid ctx := by
    unfold createSeg namedSegment; rw [he]
  simp only [hseg] at hl
  imodintro
  iframe Hperm
  iunfold namedWal
  iframe Hp
  iexists J, i, hB, hT, h0, hJ, m
  rw [he]
  iframe HB Hcb HT H0 HJ Hcj Hm Hbytes
  ipureintro
  exact ⟨⟨hb, ht, h0abs, hj⟩, hs, hmaps, hcut, hlo, hzero, hl⟩

end Perennial.EtcdGrove.restore
