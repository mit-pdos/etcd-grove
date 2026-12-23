/- The file copy and end-offset check in etcdutl's copyAndVerifyDB. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotRestoreLinked
public import Proof.io.CopyFiles
public import Proof.os.WriteLong
public import Proof.os.OffEnd
public import Proof.os.OpenFileS
public import Proof.os.WriteFileLemmas
public import Proof.os.OpenFileTruncLemmas

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [os.Assumptions]
variable {D : Data} {T : Nat} {digest : List w8 → List w8} {file : List w8}

/-- The first seek in copyAndVerifyDB lands exactly on the trailer. -/
theorem RestoreInput.wp_seekTrailer (s : RestoreInput D T digest file)
    (src : Loc) (fd : w64) (path : GoString) (r : OsFd) (o : w64) (qm : DFrac) (m : OsMeta)
    (hfd : 0 ≤ fd.toInt) (hs : m.size = file.length) :
    {{ osInv (GF := GF) ∗ os.ownFile src fd path (DFrac.own 1) ∗ os.ownOff src o ∗
       osFd fd (DFrac.own 1) r ∗ osMeta r.ino qm m }}
      (App (App (Val (src @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #(W64 (-32))))
        (Val #(W64 2)))
    {{ (off : w64) (err : GoInterface), RET (PairV #off #err);
       os.ownFile src fd path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) r ∗ osMeta r.ino qm m ∗
       ((⌜err ≠ interface.nil⌝ ∗ os.ownOff src o ∗ EtcdGrove.osErrKnown err) ∨
        (⌜err = interface.nil ∧ off = W64 ((file.length - 32 : Nat) : Int)⌝ ∗ os.ownOff src off)) }} := by
  have h32 : 32 ≤ file.length := by have := s.hasChecksum; omega
  iintro %Φ ⟨#Hinv, Hs, Ho, Hfd, Hm⟩ HΦ
  iapply Fs.wp_osMeta_size _ _ rfl r.ino qm m $$ Hm
  iintro %hmax Hm
  have hfit : file.length ≤ 0xffffffff000 := hs ▸ hmax
  wp_apply os.File.Seek.wp_proofEndSigned src fd path (DFrac.own 1) o (W64 (-32)) (DFrac.own 1)
    qm r m hfd (by omega) (by word) (by decide) $$ [Hs Ho Hfd Hm] as %off %err ⟨Hs, Hfd, Hm, Hr⟩
  · iframe Hinv Hs Ho Hfd Hm
  iapply HΦ
  iframe Hs Hfd Hm
  icases Hr with (⟨%h, Ho⟩ | Herr)
  · iright
    obtain ⟨rfl, -, rfl⟩ := h
    iframe Ho
    ipureintro
    exact ⟨rfl, by word⟩
  · ileft; iexact Herr

/-- A single successful Read can be short. The unread part of the newly
allocated checksum buffer stays zero. The following rewind can use the
returned offset in either case. -/
theorem RestoreInput.wp_readTrailer (s : RestoreInput D T digest file)
    (src : Loc) (fd : w64) (path : GoString) (r : OsFd) (sl : GoSlice)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG) (o : w64)
    (hfd : 0 ≤ fd.toInt) (hrd : r.readable = true)
    (hbs : bs.length = m.size) (he : bs.map Prod.fst = file)
    (ho : o = W64 ((file.length - 32 : Nat) : Int)) :
    {{ osInv (GF := GF) ∗ os.ownFile src fd path (DFrac.own 1) ∗ os.ownOff src o ∗
       sl ↦* (List.replicate 32 (0 : w8)) ∗ osFd fd (DFrac.own 1) r ∗
       osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs }}
      (App (Val (src @!! go.GoType.PointerType os.File.ty @!! go!"Read")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
       os.ownFile src fd path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) r ∗
       osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs ∗
       ∃ ys : List w8, sl ↦* ys ∗ ⌜ys.length = 32⌝ ∗
       ((⌜err ≠ interface.nil ∧ n = W64 0⌝ ∗ os.ownOff src o) ∨
        (∃ k : Nat, ⌜err = interface.nil ∧ n = W64 k ∧ 0 < k ∧ k ≤ 32 ∧
          ys = (digest (file.take (file.length - 32))).take k ++ List.replicate (32 - k) 0⌝ ∗
          os.ownOff src (o + W64 k))) }} := by
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  have h32 : 32 ≤ file.length := by have := s.hasChecksum; omega
  iintro %Φ ⟨#Hinv, Hs, Ho, Hsl, Hfd, Hm, Hb⟩ HΦ
  iapply Fs.wp_osMeta_size _ _ rfl r.ino qm m $$ Hm
  iintro %hmax Hm
  have hfit : file.length ≤ 0xffffffff000 := by rw [← hl, hbs]; exact hmax
  have hn : o.toNat = file.length - 32 := by word
  have hb : 0 ≤ o.toInt := by word
  have hx : (bs.drop o.toNat).length = 32 := by rw [List.length_drop]; omega
  have ht : 0 + (bs.take o.toNat).length = o.toNat := by rw [List.length_take]; omega
  icases (io.osBytes_append r.ino 0 qb (bs.take o.toNat) (bs.drop o.toNat)).1 $$ [Hb]
      with ⟨Hleft, Htail⟩
  · rw [List.take_append_drop]; iexact Hb
  wp_apply os.File.Read.wp_proofSpec src fd path (DFrac.own 1) sl (List.replicate 32 0) o
    (DFrac.own 1) qm qb r m (bs.drop o.toNat) hfd hrd hb (by simp) (by simp)
    (by rw [List.length_replicate]; omega) (by rw [List.length_replicate, hx])
    (by rw [List.length_replicate]; word) $$ [Hs Ho Hsl Hfd Hm Htail]
    as %n %err ⟨Hs, Hfd, Hm, Htail, %ys, Hsl, %hy, Hr⟩
  · rw [ht]; iframe Hinv Hs Ho Hsl Hfd Hm Htail
  iapply HΦ
  iframe Hs Hfd Hm
  isplitl [Hleft Htail]
  · have hjoin := (io.osBytes_append (GF := GF) r.ino 0 qb (bs.take o.toNat) (bs.drop o.toNat)).2
    rw [List.take_append_drop, ht] at hjoin
    iapply hjoin; iframe
  iexists ys
  rw [List.length_replicate] at hy
  iframe Hsl %hy
  icases Hr with (⟨%k, %h, Ho⟩ | ⟨%h, Ho⟩)
  · iright
    iexists k
    iframe Ho
    ipureintro
    obtain ⟨hk, hk', rfl, rfl, hv⟩ := h
    rw [List.length_replicate] at hk'
    refine ⟨rfl, rfl, hk, hk', ?_⟩
    rw [hv, List.map_drop, he, hn, s.digestMatches, List.drop_replicate]
  · ileft; iframe Ho; ipureintro; exact ⟨h.2, h.1⟩

/-- The O_RDWR | O_CREATE open in copyAndVerifyDB. A successful call at
a fresh name supplies the empty, readable and writable file at offset zero.
Even a failed open can leave a directory entry behind. -/
theorem wp_openFreshImage [go.BasicIntoValInj] (dir b : GoString) (R : Roots) (j : Ino)
    (dq : DFrac) (qc : Qp) (h : NamesH) (hb : NameOk b) (hfresh : h.cur !! b = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
        osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗ osNames j (.only [b]) (DFrac.own 1) h }}
      (App (App (App (Val (@! os.OpenFile)) (Val #(child dir b))) (Val #(W64 66))) (Val #(W32 0o600)))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err);
        osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
        ∃ o, crOut j (.only [b]) b h (DFrac.own 1) o ∗
          ((⌜err ≠ interface.nil ∧ f = null⌝ ∗ fmtErrorOkOrNil err ∗ crMeta o) ∨
           (∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ crIno b h o i⌝ ∗
             os.ownFile f fd (child dir b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
             osFd fd (DFrac.own 1) ⟨i, true, true, none, none⟩ ∗ trFile i True)) }} := by
  iintro %Φ ⟨#Hos, #Hinv, #Hsi, Hp, Hperm, Hn⟩ HΦ
  icases (osNames_join j _ _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hq, Hr⟩
  let Q := fun o => iprop(crOut (GF := GF) j (.only [b]) b h (DFrac.own (1 : Qp).half) o ∗ crMeta o)
  ihave Hau := os.osAU_triv (osNames j (.only [b]) (DFrac.own (1 : Qp).half) h) Q $$ Hr
  wp_apply os.OpenFile.wp_proofCreateS dir b (W64 66) (W32 0o600) R j (.only [b]) dq h
    (some (1 : Qp).half) (1 : Qp).half qc Q
    (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide) (by decide) (by decide)
    (by decide) hb (by simp [NameSet.Mem]) (fun _ he => by rw [hfresh] at he; cases he)
    (Qp.half_add_half 1) $$ [Hp Hperm Hq Hau] as %f %err ⟨Hp, Hperm, %o, HQ, Hout, Hr⟩
  · iframe; iframe #
  iunfold Q at HQ
  icases HQ with ⟨HQ, Hm⟩
  ihave Hout := os.crOut_join j b h o $$ [$HQ $Hout]
  iapply HΦ
  iframe Hp Hperm
  iexists o
  iframe Hout
  icases Hr with (⟨%fd, %i, %hr, Hf, Ho, Hfd⟩ | ⟨%he, Herr⟩)
  · iright
    iexists fd, i
    iframe %hr Hf Ho
    isplitl [Hfd]
    · rw [← show openFd i (W64 66 ||| W64 0x80000) = ⟨i, true, true, none, none⟩ from rfl]; iexact Hfd
    have hi := hr.2.2
    rcases o with _ | ⟨x, t, i'⟩
    · simp only [crIno, hfresh] at hi; cases hi
    · simp only [crIno] at hi
      subst i'
      isimp only [crMeta] at Hm
      iapply trFile_new i True $$ Hm
  · ileft; iframe Herr Hm; ipureintro; exact ⟨he.1, he.2.1⟩

/-- The source is rewound after reading the trailer. The output directory
must supply an empty destination since OpenFile does not request O_TRUNC. -/
theorem wp_copyImage [go.BasicIntoValInj]
    (db : Loc) (fd : w64) (name : GoString) (d : OsFd)
    (src : Loc) (sf : w64) (path : GoString) (r : OsFd)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG)
    (hwr : d.writable = true) (hrd : r.readable = true) (hfd : 0 ≤ fd.toInt) (hsf : 0 ≤ sf.toInt)
    (hbs : bs.length = m.size) (he : bs.map Prod.fst = file) :
    {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
       os.ownFile db fd name (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗ os.ownOff db (W64 0) ∗
       trFile d.ino True ∗ os.ownFile src sf path (DFrac.own 1) ∗ osFd sf (DFrac.own 1) r ∗
       os.ownOff src (W64 0) ∗ osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs }}
      (App (App (Val (@! _root_.Perennial.io.Copy))
        (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #db)))
        (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #src)))
    {{ (_n : w64) (err : GoInterface), RET (PairV #_n #err);
       os.ownFile db fd name (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗
       os.ownFile src sf path (DFrac.own 1) ∗ osFd sf (DFrac.own 1) r ∗
       osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs ∗
       ∃ (od os' : w64), os.ownOff db od ∗ os.ownOff src os' ∗
       ((⌜err ≠ interface.nil⌝ ∗ trFile d.ino False) ∨
        (⌜err = interface.nil ∧ od = W64 file.length ∧ os' = od⌝ ∗ copiedImage d.ino file)) }} := by
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  iintro %Φ ⟨#Hinv, #Hos, Hd, Hfd, Ho, Htr, Hs, Hsf, Hso, Hm, Hb⟩ HΦ
  iapply Fs.wp_osMeta_size _ _ rfl r.ino qm m $$ Hm
  iintro %hmax Hm
  unfold maxBytes at hmax
  wp_apply (io.CopyFiles.wp_proofPlain os.File.WriteAt.wp_proof_long db fd name d src sf path r
    (W64 0) qm qb m bs hwr hrd hfd hsf (by decide) (Nat.zero_le _) hbs (by omega))
    $$ [Hd Hfd Ho Htr Hs Hsf Hso Hm Hb] as %n %err
      ⟨Hd, Hfd, Hs, Hsf, Hm, Hb, Hdst, %od, %os', Ho, Hso, %ho⟩
  · iframe; iframe #
  iapply HΦ
  iframe Hd Hfd Hs Hsf Hm Hb
  iexists od, os'
  iframe Ho Hso
  by_cases h : err = interface.nil
  · iright
    obtain ⟨hs, hd⟩ := ho h
    rw [show (W64 0).toNat = 0 by rfl, Int.natCast_zero, Int.sub_zero, hl] at hd
    rw [hl] at hs
    have hok : err = interface.nil ∧ od = W64 file.length ∧ os' = od := ⟨h, hd, hs.trans hd.symm⟩
    iframe %hok
    iunfold io.copyDst at Hdst
    icases Hdst with ⟨%u, %ys, Hu, Hy, -, %hy⟩
    obtain ⟨hu, hm, -, -, -, hv⟩ := hy
    iunfold copiedImage
    iexists u, ys
    iframe Hu Hy
    ipureintro
    exact ⟨hm, hu.symm, by simpa only [show (W64 0).toNat = 0 by rfl, List.drop_zero, he] using hv h⟩
  · ileft
    iframe %h
    iapply io.copyDst_trFile $$ Hdst

/-- Successful SeekEnd yields the signed offset required by wp_truncate
and selects the checksum branch of hasChecksum. -/
theorem RestoreInput.wp_seekEnd (s : RestoreInput D T digest file)
    (db : Loc) (fd : w64) (name : GoString) (d : OsFd) (o : w64)
    (hfd : 0 ≤ fd.toInt) :
    {{ osInv (GF := GF) ∗ os.ownFile db fd name (DFrac.own 1) ∗ os.ownOff db o ∗
        osFd fd (DFrac.own 1) d ∗ copiedImage d.ino file }}
      (App (App (Val (db @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #(W64 0)))
        (Val #(W64 2)))
    {{ (off : w64) (err : GoInterface), RET (PairV #off #err);
        os.ownFile db fd name (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗ copiedImage d.ino file ∗
        ((⌜err ≠ interface.nil⌝ ∗ os.ownOff db o ∗ EtcdGrove.osErrKnown err) ∨
         (⌜err = interface.nil ∧ sint.Z off = file.length ∧ off.toNat % 512 = 32⌝ ∗ os.ownOff db off)) }} := by
  unfold copiedImage
  iintro %Φ ⟨#Hinv, Hd, Ho, Hfd, %m, %ys, %hy, Hm, Hb⟩ HΦ
  have hl := congrArg List.length hy.2.2
  simp only [List.length_map] at hl
  have hsize := hy.2.1.trans hl
  iapply Fs.wp_osMeta_size _ _ rfl d.ino _ m $$ Hm
  iintro %hmax Hm
  have hfit : file.length ≤ 0xffffffff000 := hsize ▸ hmax
  wp_apply os.File.Seek.wp_proofEnd db fd name (DFrac.own 1) o (DFrac.own 1) (DFrac.own 1)
    d m hfd (by omega) $$ [Hd Ho Hfd Hm] as %off %err ⟨Hd, Hfd, Hm, Hr⟩
  · iframe Hinv Hd Ho Hfd Hm
  iapply HΦ
  iframe Hd Hfd
  isplitl [Hm Hb]
  · iexists m, ys; iframe Hm Hb; ipureintro; exact hy
  icases Hr with (⟨%h, Ho⟩ | Herr)
  · iright
    obtain ⟨rfl, rfl⟩ := h
    iframe Ho
    ipureintro
    exact ⟨rfl, by word, by rw [show (W64 m.size).toNat = file.length by word]; exact s.hasChecksum⟩
  · ileft; iexact Herr

end Perennial.EtcdGrove.backend.SnapshotPipe
