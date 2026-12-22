/-
Lean-first (no Rocq counterpart).

# etcdapi: the lemmas of `server.snapshot`'s proof (W3e, H46, 2026-12-06)

A defs module (no proof of a function): what `Proof/.../etcdapi/server__snapshot.lean` uses beside its
callees' specs.

* `keyInv_borrow`/`keyInv_return`: the snapshot's side of `keyInv` (`SrvDefs.lean`): with a reader's share
  `r` of the key token (`srvRd`) and `snapRes`'s half of `γs` at `none`, the directory's whole call
  permission, deposited back later (`qpCode_inj` names the deposited share).
* `optsAtSyncs_noErrS`: `etcdOptions`' options are `Open`'s plain-mode options.
* `lockToks_openFd`: a fresh descriptor holds no lock.
* `streamOk_image`: a stream of writes from offset 0 of an empty file leaves exactly the bytes written.
* `fileWriterOkLe`: `fileWriter{f}` is an `io.writerOkLe` (`Tx.WriteTo`'s contract) over the file's stream
  state (`os.fileW`, `os.fileB`), from `fileWriter.Write.spec` and `os.File.Write.wp_proofLongK`/`wp_emptyK`
  (whose error counts and `osErrKnown` errors `io.writerStream` does not keep).
* `viewAU_own`: `DB.View`'s update, from the caller's whole `boltState`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.fileWriter__Write
public import Proof.os.WriterStream
public import Proof.errors.ErrStrKnown
public import Proof.io.SectionReader
public import Spec.go_etcd_io.bbolt.DB__View
public import Spec.os.RemoveDirS
public import Spec.os.RemoveAbsentS
public import Spec.os.OpenFileExclS
public import Proof.os.WriteFileLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode Net
open bbolt (Data BktData BoltEnt bktEnts)

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- **The snapshot borrows the directory's whole call permission** (`keyInv`'s free state; the writer's
state disagrees with the reader's `false`, the snapshot's own with `γs`'s `none`). -/
theorem keyInv_borrow (E : CoPset) (hE : ↑keyN ⊆ E) (sn : SrvNames) (R : Fs.Roots) (dir : GoString)
    (γs : GName) (r : Qp) :
    keyInv (GF := GF) sn R dir γs ∗ ghostVar sn.key r false ∗
        ghostVar γs (1 : Qp).half (none : Option (Nat × Nat)) ⊢ |={E}=>
      Fs.osCallPerm (Fs.callKey R dir) 1 ∗ ghostVar γs (1 : Qp).half (some (qpCode r)) := by
  iintro ⟨#Hinv, Hk, Hg⟩
  unfold keyInv
  imod inv_acc (E := E) hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with Hi
  icases Hi with (⟨Hp, Hk', Hg'⟩ | ⟨Hk', -⟩ | ⟨%r', -, -, Hg'⟩)
  · imod ghostVar_update_halves (some (qpCode r)) γs _ _ $$ Hg' Hg with ⟨Hg', Hg⟩
    imod Hclose $$ [Hk' Hk Hg'] with -
    · inext; iright; iright; iexists r; iframe
    imodintro
    iframe
  · icombine Hk Hk' gives %h
    cases h.2
  · icombine Hg Hg' gives %h
    cases h.2

/-- **The snapshot gives the permission back** (only the snapshot's own state agrees with `γs`'s
`some`, and its deposit is the snapshot's `r`). -/
theorem keyInv_return (E : CoPset) (hE : ↑keyN ⊆ E) (sn : SrvNames) (R : Fs.Roots) (dir : GoString)
    (γs : GName) (r : Qp) :
    keyInv (GF := GF) sn R dir γs ∗ Fs.osCallPerm (Fs.callKey R dir) 1 ∗
        ghostVar γs (1 : Qp).half (some (qpCode r)) ⊢ |={E}=>
      ghostVar sn.key r false ∗ ghostVar γs (1 : Qp).half (none : Option (Nat × Nat)) := by
  iintro ⟨#Hinv, Hp, Hg⟩
  unfold keyInv
  imod inv_acc (E := E) hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with Hi
  icases Hi with (⟨-, -, Hg'⟩ | ⟨-, Hg'⟩ | ⟨%r', Hk', Hk, Hg'⟩)
  · icombine Hg Hg' gives %h
    cases h.2
  · icombine Hg Hg' gives %h
    cases h.2
  · icombine Hg Hg' gives %h
    have hr : r = r' := qpCode_inj (Option.some.inj h.2)
    subst hr
    imod ghostVar_update_halves (none : Option (Nat × Nat)) γs _ _ $$ Hg' Hg with ⟨Hg', Hg⟩
    imod Hclose $$ [Hp Hk' Hg'] with -
    · inext; ileft; iframe
    imodintro
    iframe

/-- `etcdOptions`' options (`NoSync`, `NoGrowSync` off) are `Open`'s plain-mode options at any `sy`. -/
theorem optsAtSyncs_noErrS (l : Loc) (dq : DFrac) (o : bbolt.OptsM) (sy : Bool) :
    bbolt.optsAtSyncs (GF := GF) l dq o ⊢ bbolt.optsAtNoErrS l dq o sy := by
  unfold bbolt.optsAtSyncs bbolt.optsAtNoErrS bbolt.optsSyncs
  iintro ⟨%v, Hv, %h⟩
  iexists v; iframe Hv; ipureintro; exact ⟨h.1, h.2.1, fun _ => h.2.2⟩

/-- A descriptor `os.OpenFile` just made holds no lock. -/
theorem lockToks_openFd (fd : w64) (i : Fs.Ino) (fl : w64) :
    ⊢ Fs.lockToks (GF := GF) fd (Fs.openFd i fl) := by
  unfold Fs.lockToks Fs.lockTok Fs.openFd
  simp only [Fs.OsFd.lk]
  iintro
  isplitl <;> iempintro

end lemmas

/-- The size after a chain of full writes from `o0`. -/
theorem metaChain_size {o0 : Nat} {m0 : Fs.OsMeta} {a : Nat} {m : Fs.OsMeta}
    (h : os.MetaChain o0 m0 a m) : m.size = if a = 0 then m0.size else max m0.size (o0 + a) := by
  induction h with
  | nil => simp
  | @step a k m _ hk ih =>
    rw [os.pwPost_size']
    unfold Fs.pwSize
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases ha : a = 0
    · rw [if_pos ha] at ih; subst ha; omega
    · rw [if_neg ha] at ih; omega

/-- **A stream of writes from offset 0 of an empty, unmapped file** leaves exactly the bytes written,
the file's size their count. -/
theorem streamOk_image {m0 : Fs.OsMeta} {out : List w8} {m : Fs.OsMeta} {ys : List Fs.ByteG}
    (h : os.StreamOk m0 0 [] out m ys) (h0 : m0.size = 0) :
    ys.map Prod.fst = out ∧ m.size = ys.length ∧ m.maps = m0.maps := by
  obtain ⟨-, hch, -, hmaps, -, hosz, hyl, hin, -⟩ := h
  have hs := metaChain_size hch
  have hsz : m.size = out.length := by
    rw [hs, h0]
    by_cases ho : out.length = 0
    · rw [if_pos ho]; omega
    · rw [if_neg ho]; omega
  refine ⟨?_, by omega, hmaps⟩
  apply List.ext_getElem
  · rw [List.length_map]; omega
  · intro i h1 h2
    rw [List.getElem_map]
    have := (hin i h2).1
    rw [os.getD_eq_getElem ys _ i (by rw [List.length_map] at h1; exact h1),
      os.getD_eq_getElem out _ i h2] at this
    exact this

section writer
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- `fileWriter{f}` as an `io.Writer`. -/
abbrev fileWriterWi (f : Loc) : GoInterfaceOk :=
  interface.mk github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.fileWriter.ty
    #(github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.fileWriter.mk f)

/-- `fileWriter` has no `ReadFrom` (its method set is `Write`). -/
theorem writerPlain_fileWriter (f : Loc) : io.writerPlain (fileWriterWi f) := by
  have h := go.method_set_is (t := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.fileWriter.ty)
    go!"ReadFrom"
  simp only [go.methodSetLookup] at h
  exact h

/-- What a `Write` of `xs` after `out` gives, as `io.writerOkLe` states it. -/
def fwPost (p : GoSlice) (dqp : DFrac) (xs out : List w8) (W : List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (n : w64) (err : GoInterface) : IProp GF :=
  iprop(p ↦*{dqp} xs ∗
    ((⌜err = GoInterface.nil ∧ sint.Z n = xs.length⌝ ∗ W (out ++ xs)) ∨
     (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOkOrNil err ∗ http.errStrOk err ∗
      ((⌜sint.Z n < xs.length⌝ ∗ B out xs) ∨ (⌜sint.Z n = xs.length⌝ ∗ W (out ++ xs))))))

/-- **`fileWriter{f}` is a bounded writer** over the file's stream state (the file header). -/
theorem fileWriterOkLe
    (wp_fw : fileWriter.Write.spec (GF := GF) (hG := hG))
    (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac) (d : Fs.OsFd) (m0 : Fs.OsMeta) (o0 : Nat)
    (xs0 : List Fs.ByteG) (lim : Nat) (hfd : 0 ≤ fd.toInt) (hwr : d.writable = true)
    (hmaps : m0.maps = ∅) (hlim : o0 + lim < 2 ^ 62) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
        Fs.osInv (GF := GF) ⊢
      io.writerOkLe (fileWriterWi f) lim (fun _ out => os.fileW f fd name dqf dq d m0 o0 xs0 out)
        (os.fileB f fd name dqf dq d m0 o0 xs0) http.errStrOk := by
  iintro ⟨#Hpkg, #Hinv⟩
  ihave #Hsys : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  unfold io.writerOkLe
  iintro !> %p %dqp %xs %out %c %hb
  iintro !> %Φ ⟨Hp, HW⟩ HΦ
  wp_apply (wp_fw (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.fileWriter.mk f) p
      (fwPost p dqp xs out (os.fileW f fd name dqf dq d m0 o0 xs0) (os.fileB f fd name dqf dq d m0 o0 xs0)))
    $$ [Hp HW] as %n %err Hpost
  · iunfold os.fileW at HW
    icases HW with ⟨%m, %ys, %Hok, Hf, Hfd, Ho, Hm, Hbs⟩
    have Hok0 := Hok
    obtain ⟨hx0, -, hlo, hmm, hsz0, hosz, hyl, -, -⟩ := Hok
    have hmm' : m.maps = ∅ := hmm.trans hmaps
    by_cases hx : xs = []
    · subst hx
      wp_apply os.File.Write.wp_emptyK f fd name dqf p dqp _ hfd $$ [Hf Ho Hp]
        as %n %err ⟨%hn, Hf, Ho, Hp, #Hek, #Hk⟩
      · iframe; try iframe #
      iexists n, err
      isplitr
      · ipureintro; rfl
      unfold fwPost
      iframe Hp
      cases err with
      | nil =>
        ileft
        isplitr
        · ipureintro; exact ⟨rfl, by rw [hn]; rfl⟩
        iunfold os.fileW
        iexists m, ys
        rw [List.append_nil]
        iframe
        ipureintro; exact Hok0
      | ok ei =>
        iright
        isplitr
        · ipureintro; intro h; cases h
        iframe Hek
        isplitr
        · iapply errStrOk_of_osErrKnownOrNil $$ Hsys Hek Hk
        iright
        isplitr
        · ipureintro; rw [hn]; rfl
        iunfold os.fileW
        iexists m, ys
        rw [List.append_nil]
        iframe
        ipureintro; exact Hok0
    have hn : 0 < xs.length := List.length_pos_iff.2 hx
    have hL : out.length ≤ ys.length := by omega
    have hoN := os.W64_nat_toNat (o0 + out.length) (by omega)
    have hoI := os.W64_nat_toInt (o0 + out.length) (by omega)
    ihave ⟨Hb1, Hb2, Hb3⟩ := os.osBytes_split3 d.ino o0 out.length xs.length ys hL $$ Hbs
    ihave Hmc := os.mcellsAny_empty (GF := GF) m.maps (o0 + out.length) (o0 + out.length + xs.length)
      hmm'
    have hxw : ((ys.drop out.length).take xs.length).length =
        min (o0 + out.length + xs.length) m.size - (o0 + out.length) := by
      simp only [List.length_take, List.length_drop]; omega
    wp_apply (os.File.Write.wp_proofLongK f fd name dqf p xs dqp (W64 ((o0 + out.length : Nat) : Int))
        dq d m ((ys.drop out.length).take xs.length) hfd hwr (by rw [hoI]; omega) (by rw [hoN]; omega)
        hlo hn (by rw [hoN]; exact hxw) (by rw [hoI]; omega))
      $$ [Hinv Hf Ho Hp Hfd Hm Hb2 Hmc] as %n %err ⟨Hf, Hp, Hfd, -, Hres, #Hek, #Hk⟩
    · rw [hoN]; iframe Hinv Hmc; iframe
    rw [hoN]
    iexists n, err
    isplitr
    · ipureintro; rfl
    unfold fwPost
    iframe Hp
    icases Hres with (⟨%ys2, ⟨%herr, %hnn, %hpw⟩, Hm, Hb2, Ho⟩ |
      ⟨%j, %A, %E, %zs, ⟨%herr, %hjA, %hAn, -, %hnl, %hpa, %hcut, %hW⟩, Hm, Hb2, Ho⟩)
    · ileft
      isplitr
      · ipureintro
        refine ⟨herr, ?_⟩
        rw [hnn]; simp only [sint.Z]; rw [os.W64_nat_toInt xs.length (by omega)]
      iunfold os.fileW
      iexists _, _
      iframe Hf Hfd
      isplitr
      · ipureintro; exact os.StreamOk.step Hok0 hn hpw
      isplitl [Ho]
      · rw [show W64 ((o0 + out.length : Nat) : Int) + W64 (xs.length : Int) =
            W64 ((o0 + (out ++ xs).length : Nat) : Int) by
          rw [List.length_append]; simp only [W64]; push_cast; rw [← BitVec.ofInt_add]; congr 1; omega]
        iexact Ho
      iframe Hm
      have hc : (ys.drop out.length).drop xs.length = [] ∨
          ((ys.drop out.length).take xs.length).length = ys2.length := by
        by_cases hr : (ys.drop out.length).drop xs.length = []
        · exact .inl hr
        · right
          rw [hpw.1, show Fs.pwSize m.size (o0 + out.length) xs.length =
            max m.size (o0 + out.length + xs.length) by unfold Fs.pwSize; rw [if_neg (by omega)]]
          have : xs.length < (ys.drop out.length).length := by
            rcases Nat.lt_or_ge xs.length (ys.drop out.length).length with h | h
            · exact h
            · exact absurd (List.drop_eq_nil_of_le h) hr
          simp only [List.length_take, List.length_drop] at this ⊢; omega
      iapply os.osBytes_merge3 d.ino o0 out.length _ _ _ ((ys.drop out.length).take xs.length)
        (by rw [List.length_take]; omega) hc
      iframe
    · iright
      isplitr
      · ipureintro; exact herr
      iframe Hek
      isplitr
      · iapply errStrOk_of_osErrKnownOrNil $$ Hsys Hek Hk
      ileft
      isplitr
      · ipureintro
        have h2 : n.toNat < 2 ^ 62 := by omega
        simp only [sint.Z]
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      iunfold os.fileB
      iexists _, m, ys
      iframe Hf Hfd Ho
      isplitr
      · ipureintro; exact Hok0
      iright
      iexists j, A, E, zs
      iframe
      ipureintro
      exact ⟨hjA, hAn, hpa, hcut, hW⟩
  iapply HΦ
  iunfold fwPost at Hpost
  iexact Hpost

/-- **`DB.View`'s update, from the whole committed state** (`ν` its version): it commits at once, and
tells the caller the transaction's data is `D`. -/
theorem viewAU_own (γ : bbolt.BoltName) (D : Data) (ν : Nat) :
    bbolt.boltStateV (GF := GF) γ 1 D ν ⊢
      AU <{ ∃∃ (q : Qp) (D' : Data) (ν' : Nat), bbolt.boltStateV γ q D' ν' }> @ ⊤ \ ↑γ.ns, ∅
        <{ bbolt.boltStateV γ q D' ν', COMM (fun x : Data × Nat => iprop(⌜x.1 = D⌝)) (D', ν') }> := by
  refine (BI.and_intro BI.true_intro .rfl).trans (aupd_intro ?_)
  iintro ⟨-, Hα⟩
  unfold atomic_acc
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_nil, Std.Tele.app, ULift.down]
  iexists 1, D, ν
  iframe Hα
  isplit
  · iintro Hα
    imod Hclose
    imodintro
    iexact Hα
  · iintro -
    imod Hclose
    imodintro
    ipureintro; rfl

end writer

section oshelp
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

open Fs

/-- The snapshot database's namespace (`bolt.Open`'s `N`). -/
def snapDbN : Namespace := nroot.@"etcdapiSnapDb"

theorem snapDbN_osN : (↑snapDbN : CoPset) ## ↑Fs.osN := by
  unfold snapDbN Fs.osN; exact ndot_ne_disjoint nroot (by decide)

theorem snapName_ok : NameOk snapName := by decide

theorem snapName_mem : (NameSet.only [snapName]).Mem snapName := by simp [NameSet.Mem]

/-- `dirClaimAt b` when `b` holds no directory. -/
theorem dirClaimAt_notDir (b : GoString) (h : NamesH) (hn : ∀ J, h.cur !! b ≠ some (.dir J)) :
    ⊢ dirClaimAt (GF := GF) b h := by
  unfold dirClaimAt
  iintro
  iright
  ipureintro; exact hn

/-- `snap` holding a file (or nothing) needs no directory's claim. -/
theorem snapDirClaim_notDir (h : NamesH) (hn : ∀ J, h.cur !! snapName ≠ some (.dir J)) :
    ⊢ snapDirClaim (GF := GF) h :=
  dirClaimAt_notDir snapName h hn

/-- An unlink's outcome on a whole claim, as two halves (`fileutil`'s `os.rmFileOut_join`): the name gone,
or as it was; gone when the unlink was logged. -/
theorem snap_rmFileOut_join (j : Ino) (b : GoString) (i : Ino) (h : NamesH) (o : Option (Nat × Nat)) :
    rmFileOut (GF := GF) j b i h (DFrac.own (1 : Qp).half) o ∗
      rmFileOut (GF := GF) j b i h (DFrac.own (1 : Qp).half) o ⊢
      ∃ h', osNames (GF := GF) j (.only [b]) (DFrac.own 1) h' ∗
        ⌜(h'.cur !! b = none ∨ h'.cur !! b = h.cur !! b) ∧ (o.isSome → h'.cur !! b = none)⌝ := by
  unfold rmFileOut
  cases o with
  | none =>
    simp only [claimOut]
    iintro ⟨⟨-, H1⟩, ⟨-, H2⟩⟩
    iexists h
    isplitl [H1 H2]
    · iapply (osNames_join j _ _ _ h (Qp.half_add_half 1)).1 $$ [$H1 $H2]
    ipureintro; exact ⟨Or.inr rfl, fun hc => by cases hc⟩
  | some xs =>
    obtain ⟨x, s⟩ := xs
    simp only [claimOut]
    iintro ⟨⟨-, H1⟩, ⟨-, H2⟩⟩
    iexists _
    isplitl [H1 H2]
    · iapply (osNames_join j _ _ _ _ (Qp.half_add_half 1)).1 $$ [$H1 $H2]
    ipureintro
    have hn : (restrictN (.only [b]) (GMap.delete b h.cur)) !! b = none := by
      rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), GMap.lookup_delete]
    simp only [NamesH.log]
    exact ⟨Or.inl hn, fun _ => hn⟩

/-- **`os.Remove(dir/b)` with the whole claim and the whole call permission**, whatever `b` holds: afterwards
the claim, at a state whose `dirClaimAt b` the caller has (`J`'s claim back if it still holds the directory `J`),
and, when the file system does not fail on `dir/b`, holding no file at `b` (R8). -/
theorem wp_rmName
    (hRmAbs : os.Remove.specAbsentS (GF := GF) (hG := hG))
    (hRmFile : os.Remove.specFileS (GF := GF) (hG := hG))
    (hRmDir : os.Remove.specDirS (GF := GF) (hG := hG))
    (b : GoString) (hbo : NameOk b) (R : Roots) (dir : GoString) (j : Ino) (qd : Qp) (hs : NamesH) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
        osPathS R dir (DFrac.own qd) j ∗ osCallPerm (callKey R dir) 1 ∗
        osNames j (.only [b]) (DFrac.own 1) hs ∗ dirClaimAt b hs }}
      (App (Val (@! os.Remove)) (Val #(child dir b)))
    {{ (err : GoInterface), RET #err; osPathS R dir (DFrac.own qd) j ∗ osCallPerm (callKey R dir) 1 ∗
        ∃ h1, osNames j (.only [b]) (DFrac.own 1) h1 ∗ dirClaimAt b h1 ∗
          ⌜FsNoErrAt (child dir b) → ∀ i, h1.cur !! b ≠ some (.file i)⌝ }} := by
  iintro %Φ ⟨#Hpos, #Hos, #Hsi, Hp, Hperm, Hn, Hdc⟩ HΦ
  have hbm : (NameSet.only [b]).Mem b := by simp [NameSet.Mem]
  rcases hb : hs.cur !! b with _ | nd
  · wp_apply hRmAbs dir b j (.only [b]) R (DFrac.own qd) (DFrac.own 1) hs 1 hbo
      hbm hb $$ [$Hpos $Hos $Hsi $Hp $Hperm $Hn] as %err ⟨-, -, Hp, Hperm, Hn, -⟩
    iapply HΦ
    iframe Hp Hperm
    iexists hs
    iframe
    ipureintro; intro _ i hi; rw [hb] at hi; cases hi
  rcases nd with i | J
  · icases (osNames_join j _ _ _ hs (Qp.half_add_half 1)).2 $$ Hn with ⟨Hq, Hr⟩
    ihave Hau := os.osAU_triv (A := Option (Nat × Nat))
      (osNames (GF := GF) j (.only [b]) (DFrac.own (1 : Qp).half) hs)
      (rmFileOut j b i hs (DFrac.own (1 : Qp).half)) $$ Hr
    wp_apply hRmFile dir b j i R (DFrac.own qd) hs (1 : Qp).half (1 : Qp).half 1
        (rmFileOut j b i hs (DFrac.own (1 : Qp).half)) hbo hb (Qp.half_add_half 1)
      $$ [$Hpos $Hos $Hsi $Hp $Hperm $Hq $Hau] as %err ⟨-, Hp, Hperm, %o, %ho, HQ, Hout⟩
    icases snap_rmFileOut_join j _ i hs o $$ [$HQ $Hout] with ⟨%h', Hn, %hc⟩
    iapply HΦ
    iframe Hp Hperm
    iexists h'
    iframe Hn
    isplitl
    · iapply dirClaimAt_notDir
      intro J hJ
      rcases hc.1 with hc | hc <;> rw [hc] at hJ
      · cases hJ
      · rw [hb] at hJ; cases hJ
    ipureintro; intro hne i' hi'
    rw [hc.2 (ho.1 (ho.2 hne))] at hi'; cases hi'
  · iunfold dirClaimAt at Hdc
    icases Hdc with (⟨%J', %hJ, %hJJ, HJ⟩ | %hnd)
    · rw [hb] at hJJ
      cases hJJ
      wp_apply hRmDir dir b j J R qd hs hJ hbo hb
        $$ [$Hpos $Hos $Hsi $Hp $Hperm $Hn $HJ] as %err ⟨-, Hp, Hperm, HJ, %h', Hn, %hc⟩
      iapply HΦ
      iframe Hp Hperm
      iexists h'
      iframe Hn
      rcases hc.1 with hc1 | ⟨rfl, -⟩
      · isplitl
        · iapply dirClaimAt_notDir
          intro J'' hJ''
          rw [hc1] at hJ''; cases hJ''
        ipureintro; intro _ i' hi'; rw [hc1] at hi'; cases hi'
      · isplitl
        · unfold dirClaimAt
          ileft
          iexists J, hJ
          iframe HJ
          ipureintro; exact hb
        ipureintro; intro _ i' hi'; rw [hb] at hi'; cases hi'
    · exact absurd hb (hnd J)

/-- **`os.OpenFile(dir/snap, flag)` with `O_CREATE|O_EXCL`**, the whole claim held: a fresh empty file
`i` at `snap`, or an error and the claim at a state whose `snapDirClaim` the caller has. -/
theorem wp_createSnap
    (hOpenX : os.OpenFile.specCreateExclS (GF := GF) (hG := hG))
    (R : Roots) (dir : GoString) (j : Ino) (qd qc : Qp) (h1 : NamesH) (flag : w64) (perm : w32)
    (hx : OpenExclOk (flag ||| W64 0x80000).toNat) (hpm : perm &&& W32 0o600 = W32 0o600) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
        osPathS R dir (DFrac.own qd) j ∗ osCallPerm (callKey R dir) qc ∗
        osNames j (.only [snapName]) (DFrac.own 1) h1 ∗ snapDirClaim h1 }}
      (App (App (App (Val (@! os.OpenFile)) (Val #(child dir snapName))) (Val #flag)) (Val #perm))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R dir (DFrac.own qd) j ∗
        osCallPerm (callKey R dir) qc ∗
        ((∃ (fd : w64) (i : Ino) (h2 : NamesH), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧
              h2.cur !! snapName = some (.file i)⌝ ∗
            os.ownFile f fd (child dir snapName) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000)) ∗ osMeta i (DFrac.own 1) newMeta ∗
            osNames j (.only [snapName]) (DFrac.own 1) h2) ∨
         (⌜err ≠ interface.nil⌝ ∗ ∃ h2, osNames j (.only [snapName]) (DFrac.own 1) h2 ∗ snapDirClaim h2)) }} := by
  iintro %Φ ⟨#Hpos, #Hos, #Hsi, Hp, Hperm, Hn, Hdc⟩ HΦ
  icases (osNames_join j _ _ _ h1 (Qp.half_add_half 1)).2 $$ Hn with ⟨Hn, Hnr⟩
  ihave Hau := os.osAU_triv (A := Option (Nat × Nat × Ino))
    (osNames (GF := GF) j (.only [snapName]) (DFrac.own (1 : Qp).half) h1)
    (fun o => iprop(crOut j (.only [snapName]) snapName h1 (DFrac.own (1 : Qp).half) o ∗ crMeta o)) $$ Hnr
  wp_apply hOpenX dir snapName flag perm R j (DFrac.own qd) h1 (1 : Qp).half (1 : Qp).half qc
      (fun o => iprop(crOut j (.only [snapName]) snapName h1 (DFrac.own (1 : Qp).half) o ∗ crMeta o)) hx snapName_ok
      (Qp.half_add_half 1) hpm
    $$ [$Hpos $Hos $Hsi $Hp $Hperm $Hn $Hau] as %f %err ⟨Hp, Hperm, %oc, ⟨Ho1, Hm⟩, Ho2, %hne, Hr⟩
  ihave Ho := os.crOut_join j snapName h1 oc $$ [$Ho1 $Ho2]
  rcases oc with _ | ⟨x, s0, i⟩
  · icases Hr with (⟨%fd, %x, %s0, %i, %hres, -, -, -⟩ | ⟨%herr, -⟩)
    · obtain ⟨-, -, hc, -⟩ := hres
      cases hc
    iapply HΦ
    iframe Hp Hperm
    iright
    isplitr
    · ipureintro; exact herr.1
    iexists h1
    unfold crOut
    iframe
  unfold crOut crMeta
  icases Ho with ⟨%hcr0, -, Hn⟩
  have hcur : (h1.log x (crEnt j snapName i s0) (<[snapName := Node.file i]> h1.cur)).cur !! snapName =
      some (.file i) := by
    simp [NamesH.log]
  icases Hr with (⟨%fd, %x', %s', %i', %hres, Hf, Hoff, Hfd⟩ | ⟨%herr, -⟩)
  · obtain ⟨rfl, hfd0, hc, -⟩ := hres
    cases hc
    iapply HΦ
    iframe Hp Hperm
    ileft
    iexists fd, i, _
    iframe Hf Hoff Hfd Hm Hn
    ipureintro; exact ⟨rfl, hfd0, hcur⟩
  · iapply HΦ
    iframe Hp Hperm
    iright
    isplitr
    · ipureintro; exact herr.1
    iexists _
    iframe Hn
    iapply snapDirClaim_notDir
    intro J hJ
    rw [hcur] at hJ; cases hJ

/-- `bolt.Open`'s claim back, from a name that held a file: `snap` holds a file still. -/
theorem crOut_snapFile (j : Ino) (h : NamesH) (i : Ino) (hb : h.cur !! snapName = some (.file i))
    (oc : Option (Nat × Nat × Ino)) :
    crOut (GF := GF) j (.only [snapName]) snapName h (DFrac.own 1) oc ⊢
      ∃ h', osNames j (.only [snapName]) (DFrac.own 1) h' ∗ ⌜∃ i', h'.cur !! snapName = some (.file i')⌝ := by
  rcases oc with _ | ⟨x, s0, i'⟩
  · unfold crOut
    iintro Hn
    iexists h
    iframe Hn
    ipureintro; exact ⟨i, hb⟩
  · unfold crOut
    iintro ⟨-, -, Hn⟩
    iexists _
    iframe Hn
    ipureintro; exact ⟨i', by simp [NamesH.log]⟩

end oshelp

end bbolt_etcdapi
end EtcdGrove
end Perennial
