/-
The restore copy from an ordinary *os.File to a streaming accumulator.  The
full-write premise leaves the writer state indexed by exactly the bytes
consumed, including the prefix on a failed read.  No digest property is used.
-/
module

public import Proof.io.CopyGeneric
public import Proof.errors.ErrKnown
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotRestoreLinked

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [os.Assumptions]

/-- Successful full writes for the nonempty chunks used by io.Copy. -/
def hashWrite (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF) : IProp GF :=
  iprop(□ ∀ (sl : GoSlice) (c ws : List w8) (Φ : val → IProp GF),
    ⌜0 < c.length ∧ c.length ≤ 32768⌝ -∗
    hashState h ws -∗ sl ↦* c -∗
    (hashState h (ws ++ c) -∗ sl ↦* c -∗ Φ (PairV #(W64 c.length) #GoInterface.nil)) -∗
    WP (App (Val #(methods h.ty go!"Write" h.v)) (Val #sl)) {{ Φ }})

instance hashWrite_persistent (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF) :
    Persistent (hashWrite h hashState) := by
  unfold hashWrite; infer_instance

/-- The fallback loop on fileWithoutWriteTo, adapted from io.wp_copyGeneric. -/
private theorem io.Copy.wp_proofHashGeneric
    (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF)
    (f : Loc) (fds : w64) (ns : GoString) (ds : OsFd) (m : OsMeta) (qm qb : DFrac) (bs : List ByteG)
    (hrf : go.typeSetContains h.ty _root_.Perennial.io.ReaderFrom.ty = false)
    (hfds : 0 ≤ fds.toInt) (hrd : ds.readable = true)
    (hbs : bs.length = m.size) (hm : m.size < 2 ^ 61) :
    {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗
        hashWrite h hashState ∗ hashState h [] ∗
        os.ownFile f fds ns (DFrac.own 1) ∗ osFd fds (DFrac.own 1) ds ∗
        os.ownOff f (W64 0) ∗ osMeta ds.ino qm m ∗ osBytes ds.ino 0 qb bs }}
      (App (App (Val (@! _root_.Perennial.io.Copy)) (Val #(GoInterface.ok h)))
        (Val #(interface.mkOk os.fileWithoutWriteTo.ty #(os.fileWithoutWriteTo.mk os.noWriteTo.mk f))))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        os.ownFile f fds ns (DFrac.own 1) ∗ osFd fds (DFrac.own 1) ds ∗
        os.ownOff f n ∗ osMeta ds.ino qm m ∗ osBytes ds.ino 0 qb bs ∗ osErrKnown err ∗
        ∃ j : Nat, ⌜j ≤ bs.length ∧ n = W64 j ∧ (err = interface.nil → j = bs.length) ∧ (FsNoErr → err = interface.nil)⌝ ∗
          hashState h ((bs.map Prod.fst).take j) }} := by
  obtain ⟨td, vd⟩ := h
  wp_start as ⟨#Hinv, #Hio, #Hwr, HW, Hf, Hfds, Hos, Hm, Hbs⟩
  change go.typeSetContains td _root_.Perennial.io.ReaderFrom.ty = false at hrf
  ihave Hi := _root_.Perennial.io.isInit_access $$ Hio
  icases Hi with ⟨-, #HSW, #HIW, -, #HEOF, -⟩
  iunfold errors.newVar at HSW HIW HEOF
  icases HSW with ⟨%xsw, #HSW, -⟩
  icases HIW with ⟨%xiw, #HIW, -⟩
  icases HEOF with ⟨%xeof, #HEOF, -⟩
  have hwt : go.typeSetContains os.fileWithoutWriteTo.ty _root_.Perennial.io.WriterTo.ty = false := by
    rw [go.typeSetContains_underlying, go.typeSetElemsContains_cons,
      go.typeSetElemContains_method_none _ (by
        simp [go.methodSetLookup_cons, go.methodSetLookup_nil])]
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  simp only [hwt]
  wp_auto
  simp only [hrf]
  wp_auto
  wp_apply (wp_slice_make2 (V := w8) (W64 32768)) as %sl ⟨Hsl, -⟩
  · ipureintro; decide
  ihave HI : (∃ (j : Nat) (bv : List w8),
      "written" ∷ written_ptr ↦ W64 j ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗ "buf" ∷ buf_ptr ↦ sl ∗
      "Hsl" ∷ sl ↦* bv ∗ "HW" ∷ hashState ⟨td, vd⟩ ((bs.map Prod.fst).take j) ∗
      "Hf" ∷ os.ownFile f fds ns (DFrac.own 1) ∗ "Hfds" ∷ osFd fds (DFrac.own 1) ds ∗
      "Hos" ∷ os.ownOff f (W64 j) ∗ "Hm" ∷ osMeta ds.ino qm m ∗ "Hbs" ∷ osBytes ds.ino 0 qb bs ∗
      "%Hbounds" ∷ ⌜bv.length = 32768 ∧ j ≤ bs.length⌝ : IProp GF)
      $$ [written err buf Hsl HW Hf Hfds Hos Hm Hbs]
  · iexists 0, _
    simp only [List.take_zero]
    iframe
    ipureintro
    exact ⟨List.length_replicate .., Nat.zero_le _⟩
  wp_for HI
  try simp only [_root_.decide_true, ↓reduceIte]
  try wp_auto
  wp_method_call
  wp_call
  obtain ⟨Hbv, hj⟩ := Hbounds
  have hbvne : bv ≠ [] := by intro h; rw [h] at Hbv; simp at Hbv
  have hojI := os.cfr_natInt j (by omega)
  have hojN := (os.cfr_natZ j (by omega)).2
  wp_apply (os.File.Read.wp_proofEof f fds ns (DFrac.own 1) sl bv (W64 j) (DFrac.own 1) qm qb ds m bs _
    hfds hrd (by omega) hbs (by rw [hojI, Hbv]; omega))
    $$ [Hf Hos Hsl Hfds Hm Hbs] as %nr %er ⟨Hf, Hfds, Hm, Hbs, %k, %hk, Hsl, Hos, Her⟩
  · iframe; iframe #
  obtain ⟨rfl, hkbv, hkbs⟩ := hk
  rw [hojN] at hkbs
  rw [hojN]
  have hkZ : sint.Z (W64 (k : Int)) = k := (os.cfr_natZ k (by omega)).1
  have hkN : (W64 (k : Int)).toNat = k := (os.cfr_natZ k (by omega)).2
  have hz0 : sint.Z (W64 0) = 0 := rfl
  icases Her with (%he | %he | ⟨%hk0, %pe, %hpe, -, %e, %he0, Her⟩)
  · -- `nil`, `k > 0` bytes: write them
    obtain ⟨rfl, hk0⟩ := he
    have hkp : 0 < k := by rcases hk0 with h | h; exact h; exact absurd h hbvne
    rw [decide_eq_true (show sint.Z (W64 0) < sint.Z (W64 (k : Int)) by rw [hkZ, hz0]; omega)]
    wp_auto
    ihave %Hwf := ownSlice_wf $$ Hsl
    ihave %Hlen := ownSlice_len $$ Hsl
    have hrl : (((bs.map Prod.fst).drop j).take k ++ bv.drop k).length = 32768 := by
      simp only [List.length_append, List.length_take, List.length_drop, List.length_map]; omega
    have hsll : sint.Z sl.len = 32768 := by
      have h1 := Hlen.1; have h2 := Hlen.2
      simp only [sint.nat, sint.Z, List.length_append, List.length_take, List.length_drop,
        List.length_map] at h1 h2 ⊢; omega
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (k : Int)) ∧
        sint.Z (W64 (k : Int)) ≤ sint.Z sl.cap := by
      rw [hz0, hkZ]; refine ⟨Int.le_refl _, by omega, ?_⟩
      have := Hwf.2; simp only [sint.Z] at this hsll ⊢; omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_auto
    icases (ownSlice_split_all (W64 (k : Int)) sl _ _ ⟨by rw [hkZ]; omega, by rw [hkZ, hsll]; omega⟩).1 $$ Hsl
      with ⟨Hs1, Hs2⟩
    have hsk : sint.nat (W64 (k : Int)) = k := by
      have : sint.nat (W64 (k : Int)) = (sint.Z (W64 (k : Int))).toNat := rfl
      rw [this, hkZ]; simp
    have hdata : (((bs.map Prod.fst).drop j).take k ++ bv.drop k).take (sint.nat (W64 (k : Int))) =
        ((bs.map Prod.fst).drop j).take k := by
      have hl1 : k ≤ (((bs.map Prod.fst).drop j).take k).length := by
        simp only [List.length_take, List.length_drop, List.length_map]; omega
      rw [hsk, List.take_append_of_le_length hl1, List.take_take, Nat.min_self]
    rw [hdata]
    have hdl : (((bs.map Prod.fst).drop j).take k).length = k := by
      simp only [List.length_take, List.length_drop, List.length_map]; omega
    iunfold hashWrite at Hwr
    wp_apply Hwr $$ %_ %(((bs.map Prod.fst).drop j).take k) %((bs.map Prod.fst).take j) [] HW Hs1
      as HW Hs1
    · ipureintro; omega
    rw [hdl]
    rw [decide_eq_false (show ¬ sint.Z (W64 (k : Int)) < sint.Z (W64 0) by rw [hkZ, hz0]; omega)]
    wp_auto
    rw [decide_eq_false (show ¬ sint.Z (W64 (k : Int)) < sint.Z (W64 (k : Int)) by omega)]
    wp_auto
    rw [← List.take_add]
    wp_for_post
    iframe
    iexists (j + k), (((bs.map Prod.fst).drop j).take k ++
      (((bs.map Prod.fst).drop j).take k ++ bv.drop k).drop (sint.nat (W64 (k : Int))))
    rw [os.cfr_W64_add]
    iframe
    isplitl [Hs1 Hs2]
    · have e := ownSlice_combine (GF := GF) (V := w8) (W64 (k : Int)) sl (DFrac.own 1)
        (((bs.map Prod.fst).drop j).take k)
        ((((bs.map Prod.fst).drop j).take k ++ bv.drop k).drop (sint.nat (W64 (k : Int))))
        (W64 0) sl.len ⟨by rw [hdl, hsk]; rfl, by decide, by rw [hz0, hkZ]; omega, by rw [hkZ, hsll]; omega⟩
      iapply ownSlice_trivial_slice_2
      iapply e $$ Hs1 Hs2
    ipureintro
    simp only [List.length_append, List.length_drop, List.length_take, List.length_map, hsk]
    omega
  · -- `io.EOF` at the source's end: the copy is done
    obtain ⟨hk0, -, hend, rfl⟩ := he
    subst hk0
    rw [decide_eq_false (show ¬ sint.Z (W64 0) < sint.Z (W64 ((0 : Nat) : Int)) by decide)]
    repeat (first | wp_if_destruct | wp_auto)
    wp_for_post
    iapply HΦ
    rw [show W64 (j : Int) + W64 ((0 : Nat) : Int) = W64 (j : Int) by simp]
    iframe
    isplitr
    · iapply osErrKnown_nil
    ipureintro; exact ⟨hj, rfl, (fun _ => by omega), fun _ => rfl⟩
  · -- an errno: the copy ends with its error
    obtain ⟨hk0, hne⟩ := hk0
    subst hk0 hpe
    rw [decide_eq_false (show ¬ sint.Z (W64 0) < sint.Z (W64 ((0 : Nat) : Int)) by decide)]
    repeat (first | wp_if_destruct | wp_auto)
    wp_for_post
    iapply HΦ
    rw [show W64 (j : Int) + W64 ((0 : Nat) : Int) = W64 (j : Int) by simp]
    iframe
    isplitl [Her]
    · iapply osErrKnown_pathErr _ e he0 $$ Her
    ipureintro; exact ⟨hj, rfl, (fun h => by cases h), fun h => (hne h.on).elim⟩

private theorem os.File.WriteTo.wp_proofHash
    (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF)
    (f : Loc) (fds : w64) (ns : GoString) (ds : OsFd) (m : OsMeta) (qm qb : DFrac) (bs : List ByteG)
    (hsc : go.typeSetContains h.ty _root_.Perennial.syscall.Conn.ty = false)
    (hrf : go.typeSetContains h.ty _root_.Perennial.io.ReaderFrom.ty = false)
    (hfds : 0 ≤ fds.toInt) (hrd : ds.readable = true)
    (hbs : bs.length = m.size) (hm : m.size < 2 ^ 61) :
    {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
        hashWrite h hashState ∗ hashState h [] ∗
        os.ownFile f fds ns (DFrac.own 1) ∗ osFd fds (DFrac.own 1) ds ∗
        os.ownOff f (W64 0) ∗ osMeta ds.ino qm m ∗ osBytes ds.ino 0 qb bs }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"WriteTo"))
        (Val #(GoInterface.ok h)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        os.ownFile f fds ns (DFrac.own 1) ∗ osFd fds (DFrac.own 1) ds ∗
        os.ownOff f n ∗ osMeta ds.ino qm m ∗ osBytes ds.ino 0 qb bs ∗ osErrKnown err ∗
        ∃ j : Nat, ⌜j ≤ bs.length ∧ n = W64 j ∧ (err = interface.nil → j = bs.length) ∧ (FsNoErr → err = interface.nil)⌝ ∗
          hashState h ((bs.map Prod.fst).take j) }} := by
  obtain ⟨td, vd⟩ := h
  change go.typeSetContains td _root_.Perennial.syscall.Conn.ty = false at hsc
  wp_start as ⟨#Hinv, #Hos, #Hwr, HW, Hf, Hfds, Hfo, Hm, Hbs⟩
  iunfold os.ownFile at Hf
  icases Hf with ⟨%ins, #Hfp, Hsfd, #Hsn, #Hssys⟩
  ihave %hfn := typedPointsto_not_null f _ _ $$ Hfp
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  try wp_auto
  wp_method_call
  wp_call
  try wp_auto
  rw [decide_eq_false hfn]
  wp_auto
  wp_method_call
  wp_call
  try wp_auto
  wp_func_call
  wp_call
  try wp_auto
  simp only [hsc]
  wp_auto
  rw [show (zero_val Bool) = false from rfl]
  wp_auto
  wp_func_call
  wp_call
  try wp_auto
  rw [show (zeroValDef : os.noWriteTo) = os.noWriteTo.mk from rfl]
  wp_apply (io.Copy.wp_proofHashGeneric ⟨td, vd⟩ hashState f fds ns ds m qm qb bs hrf hfds hrd hbs hm)
    $$ [HW Hsfd Hfds Hfo Hm Hbs] as %n %err Hres
  · iunfold os.ownFile
    iframe; iframe #
  iapply HΦ
  iexact Hres

/-- Restore-side io.Copy(h, db) after truncation and rewind. On a clean EOF
the whole image has been sent to h. Even on failure the count, the source
offset and the prefix sent to h agree, and the file contents are unchanged. -/
theorem io.Copy.wp_proofHashImage [go.BasicIntoValInj]
    (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF)
    (db : Loc) (fd : w64) (name : GoString) (d : OsFd) (file : List w8)
    (hsc : go.typeSetContains h.ty _root_.Perennial.syscall.Conn.ty = false)
    (hrf : go.typeSetContains h.ty _root_.Perennial.io.ReaderFrom.ty = false)
    (hrd : d.readable = true) (hfd : 0 ≤ fd.toInt) (hfit : file.length < 2 ^ 61) :
    {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
        hashWrite h hashState ∗ hashState h [] ∗
        os.ownFile db fd name (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗
        os.ownOff db (W64 0) ∗ copiedImage d.ino file }}
      (App (App (Val (@! _root_.Perennial.io.Copy)) (Val #(GoInterface.ok h)))
        (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #db)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        os.ownFile db fd name (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗
        os.ownOff db n ∗ copiedImage d.ino file ∗ osErrKnown err ∗
        ∃ j : Nat, ⌜j ≤ file.length ∧ n = W64 j ∧ (err = interface.nil → j = file.length) ∧ (FsNoErr → err = interface.nil)⌝ ∗
          hashState h (file.take j) }} := by
  obtain ⟨td, vd⟩ := h
  wp_start as ⟨#Hinv, #Hos, #Hwr, HW, Hf, Hfd, Ho, Hfile⟩
  iunfold copiedImage at Hfile
  icases Hfile with ⟨%m, %bs, %hb, Hm, Hbs⟩
  have he := hb.2.2
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  have hwt : go.typeSetContains (go.GoType.PointerType os.File.ty)
      _root_.Perennial.io.WriterTo.ty = true := by go_type_set
  simp only [hwt, ↓reduceIte]
  wp_auto
  wp_apply (os.File.WriteTo.wp_proofHash ⟨td, vd⟩ hashState db fd name d m (DFrac.own 1) (DFrac.own 1)
    bs hsc hrf hfd hrd hb.2.1.symm (by rw [hb.2.1, hl]; exact hfit))
    $$ [HW Hf Hfd Ho Hm Hbs] as %n %err ⟨Hf, Hfd, Ho, Hm, Hbs, He, %j, %hj, HW⟩
  · iframe; iframe #
  iapply HΦ
  rw [hl] at hj
  rw [he]
  iframe
  isplitl [Hm Hbs]
  · iunfold copiedImage
    iexists m, bs
    iframe
    ipureintro; exact hb
  ipureintro; exact hj

end Perennial.EtcdGrove.backend.SnapshotPipe

namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A successful Write consumes every supplied byte and returns the same
fraction of the input slice. The caller may keep another fraction. -/
def hashWriteFull (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF) : IProp GF :=
  iprop(□ ∀ (sl : GoSlice) (dq : DFrac) (chunk ws : List w8),
    {{ sl ↦*{dq} chunk ∗ hashState h ws }}
      (App (Val #(methods h.ty go!"Write" h.v)) (Val #sl))
    {{ RET (PairV #(W64 chunk.length) #GoInterface.nil);
       sl ↦*{dq} chunk ∗ hashState h (ws ++ chunk) }})

instance hashWriteFull_persistent (h : GoInterfaceOk)
    (hashState : GoInterfaceOk → List w8 → IProp GF) :
    Persistent (hashWriteFull h hashState) := by
  unfold hashWriteFull; infer_instance

/-- The copy loop temporarily lends the full input slice. -/
theorem hashWrite_of_full (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF) :
    hashWriteFull h hashState ⊢ hashWrite h hashState := by
  unfold hashWriteFull hashWrite
  iintro #Hw !> %sl %chunk %ws %Φ %_ HW Hsl HΦ
  iapply Hw $$ %sl %(DFrac.own 1) %chunk %ws [Hsl HW]
  · iframe
  inext
  iintro ⟨Hsl, HW⟩
  iapply HΦ $$ HW Hsl

/-- Below the SHA-256 length limit, Sum(nil) returns an owned slice and preserves the state. -/
def hashSum (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF)
    (digest : List w8 → List w8) : IProp GF :=
  iprop(□ ∀ (ws : List w8) (_ : ws.length < 2 ^ 61),
    {{ hashState h ws }}
      (App (Val #(methods h.ty go!"Sum" h.v)) (Val #slice.nil))
    {{ (sl : GoSlice), RET #sl; sl ↦* digest ws ∗ hashState h ws }})

instance hashSum_persistent (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF)
    (digest : List w8 → List w8) : Persistent (hashSum h hashState digest) := by
  unfold hashSum; infer_instance

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {D : Data} {T : Nat} {digest : List w8 → List w8} {file : List w8}

/-- Once io.Copy has consumed the truncated file, the result of Sum(nil)
equals the transmitted trailer. The unchanged image and its receipt give
the bbolt precondition independently of the digest calculation. -/
theorem RestoreInput.wp_sumImage (s : RestoreInput D T digest file) (i : Ino)
    (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hfit : file.length - 32 ≤ bbolt.boltMaxMapSize) :
    {{ hashSum h hashState digest ∗ hashState h (file.take (file.length - 32)) ∗
       copiedImage i (file.take (file.length - 32)) ∗ ⧖ T }}
      (App (Val #(methods h.ty go!"Sum" h.v)) (Val #slice.nil))
    {{ (sl : GoSlice), RET #sl;
       sl ↦* file.drop (file.length - 32) ∗ hashState h (file.take (file.length - 32)) ∗
       bbolt.fileHoldsM i D }} := by
  iintro %Φ ⟨#Hsum, HW, Himg, HT⟩ HΦ
  iunfold hashSum at Hsum
  have hbound : (file.take (file.length - 32)).length < 2 ^ 61 := by
    rw [List.length_take]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_left _ _) hfit)
      (show bbolt.boltMaxMapSize < 2 ^ 61 by decide)
  iapply Hsum $$ %(file.take (file.length - 32)) %hbound HW
  inext
  iintro %sl ⟨Hsl, HW⟩
  iapply HΦ
  rw [s.digestMatches]
  iframe Hsl HW
  iapply s.fileHoldsM i hfit $$ [Himg HT]
  iframe

end Perennial.EtcdGrove.backend.SnapshotPipe
