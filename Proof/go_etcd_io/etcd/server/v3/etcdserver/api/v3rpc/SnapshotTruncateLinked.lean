/- Staged file operations in copyAndVerifyDB, from the copy into an empty
database through the checksum branch and rewind for verification. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotCopyLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [os.Assumptions]
variable {D : Data} {T : Nat} {digest : List w8 → List w8} {file : List w8}

omit [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt] go_gctx in
/-- The signed remainder used by hasChecksum agrees with the byte count
test at the nonnegative end offset. -/
theorem RestoreInput.hasChecksum_srem (s : RestoreInput D T digest file)
    (off : w64) (hoff : sint.Z off = file.length) :
    BitVec.srem off (W64 512) = W64 32 := by
  have hx : off.msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not, Nat.not_le]; word
  rw [BitVec.srem, hx, show (W64 512).msb = false by decide]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.umod_eq, BitVec.toNat_umod]
  rw [show off.toNat = file.length by word]
  exact s.hasChecksum

/-- A one-use proof for the pending Truncate call. The offset is owned
separately since the call leaves it at the old end even on success. -/
def truncateImageAt (db : Loc) (fd : w64) (name : GoString) (d : OsFd)
    (file : List w8) (off : w64) : IProp GF :=
  iprop(∀ Ψ : val → IProp GF,
    ▷ (∀ err : GoInterface, os.ownFile db fd name (DFrac.own 1) ∗
        osFd fd (DFrac.own 1) d ∗ fmtErrorOkOrNil err ∗
        (⌜err ≠ interface.nil⌝ ∨
          (⌜err = interface.nil⌝ ∗ copiedImage d.ino (file.take (file.length - 32)))) -∗ Ψ #err) -∗
    WP (App (Val (db @!! go.GoType.PointerType os.File.ty @!! go!"Truncate")) (Val #(off - W64 32)))
      {{ Ψ }})

def seekImageResult (db : Loc) (fd : w64) (name : GoString) (d : OsFd)
    (file : List w8) (o off : w64) (err : GoInterface) : IProp GF :=
  iprop(
    (⌜err ≠ interface.nil⌝ ∗ osErrKnown err ∗ os.ownFile db fd name (DFrac.own 1) ∗
      os.ownOff db o ∗ osFd fd (DFrac.own 1) d ∗ copiedImage d.ino file) ∨
    (⌜err = interface.nil ∧ sint.Z off = file.length ∧ BitVec.srem off (W64 512) = W64 32⌝ ∗
      os.ownOff db off ∗ truncateImageAt db fd name d file off))

/-- If the seek succeeds, the checksum branch is taken and the actual
returned offset can be used to remove exactly the trailer. -/
theorem RestoreInput.wp_seekEndTruncate (s : RestoreInput D T digest file)
    (db : Loc) (fd : w64) (name : GoString) (d : OsFd) (o : w64)
    (hfd : 0 ≤ fd.toInt) (hwr : d.writable = true) (hfit : file.length ≤ 0xffffffff000) :
    {{ osInv (GF := GF) ∗ os.ownFile db fd name (DFrac.own 1) ∗ os.ownOff db o ∗
        osFd fd (DFrac.own 1) d ∗ copiedImage d.ino file }}
      (App (App (Val (db @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #(W64 0)))
        (Val #(W64 2)))
    {{ (off : w64) (err : GoInterface), RET (PairV #off #err);
        seekImageResult db fd name d file o off err }} := by
  iintro %Φ ⟨#Hinv, Hd, Ho, Hfd, Himg⟩ HΦ
  wp_apply s.wp_seekEnd db fd name d o hfd hfit $$ [Hd Ho Hfd Himg]
    as %off %err ⟨Hd, Hfd, Himg, Hr⟩
  · iframe Hinv Hd Ho Hfd Himg
  iapply HΦ
  iunfold seekImageResult
  icases Hr with (⟨%he, Ho, Herr⟩ | ⟨%he, Ho⟩)
  · ileft
    iframe %he Herr Hd Ho Hfd Himg
  iright
  iframe Ho
  isplitr
  · ipureintro
    exact ⟨he.1, he.2.1, s.hasChecksum_srem off he.2.1⟩
  iunfold truncateImageAt
  iintro %Ψ HΨ
  iapply (s.wp_truncate db fd name (DFrac.own 1) off (DFrac.own 1) d hfd hwr he.2.1)
    $$ [Hd Hfd Himg] HΨ
  iframe Hinv Hd Hfd Himg

/-- After a successful copy the destination resources justify the next
two calls. The source resources are returned independently in both cases. -/
theorem RestoreInput.wp_copySeekTruncate [go.BasicIntoValInj] (s : RestoreInput D T digest file)
    (db : Loc) (fd : w64) (name : GoString) (d : OsFd)
    (src : Loc) (sf : w64) (path : GoString) (r : OsFd)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG)
    (hwr : d.writable = true) (hrd : r.readable = true) (hfd : 0 ≤ fd.toInt) (hsf : 0 ≤ sf.toInt)
    (hbs : bs.length = m.size) (he : bs.map Prod.fst = file) (hfit : file.length ≤ 0xffffffff000) :
    {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
       os.ownFile db fd name (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗ os.ownOff db (W64 0) ∗
       trFile d.ino True ∗ os.ownFile src sf path (DFrac.own 1) ∗ osFd sf (DFrac.own 1) r ∗
       os.ownOff src (W64 0) ∗ osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs }}
      (App (App (Val (@! _root_.Perennial.io.Copy))
        (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #db)))
        (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #src)))
    {{ (_n : w64) (err : GoInterface), RET (PairV #_n #err);
       os.ownFile src sf path (DFrac.own 1) ∗ osFd sf (DFrac.own 1) r ∗
       osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs ∗
       ∃ (od os' : w64), os.ownOff src os' ∗
       ((⌜err ≠ interface.nil⌝ ∗ os.ownFile db fd name (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗
          os.ownOff db od ∗ trFile d.ino False) ∨
        (⌜err = interface.nil ∧ od = W64 file.length ∧ os' = od⌝ ∗
          ∀ Ψ : val → IProp GF,
            ▷ (∀ (off : w64) (e : GoInterface),
              seekImageResult db fd name d file od off e -∗ Ψ (PairV #off #e)) -∗
            WP (App (App (Val (db @!! go.GoType.PointerType os.File.ty @!! go!"Seek"))
              (Val #(W64 0))) (Val #(W64 2))) {{ Ψ }})) }} := by
  iintro %Φ ⟨#Hinv, #Hos, Hd, Hfd, Ho, Htr, Hs, Hsf, Hso, Hm, Hb⟩ HΦ
  wp_apply (wp_copyImage db fd name d src sf path r qm qb m bs hwr hrd hfd hsf hbs he hfit)
    $$ [Hd Hfd Ho Htr Hs Hsf Hso Hm Hb] as %n %err
      ⟨Hd, Hfd, Hs, Hsf, Hm, Hb, %od, %os', Ho, Hso, Hr⟩
  · iframe; iframe #
  iapply HΦ
  iframe Hs Hsf Hm Hb
  iexists od, os'
  iframe Hso
  icases Hr with (⟨%he, Htr⟩ | ⟨%he, Himg⟩)
  · ileft
    iframe %he Hd Hfd Ho Htr
  iright
  iframe %he
  iintro %Ψ HΨ
  iapply (s.wp_seekEndTruncate db fd name d od hfd hwr hfit) $$ [Hd Ho Hfd Himg] HΨ
  iframe Hinv Hd Ho Hfd Himg

end Perennial.EtcdGrove.backend.SnapshotPipe
