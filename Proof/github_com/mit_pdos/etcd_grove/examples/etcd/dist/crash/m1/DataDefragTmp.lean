/- Crash recovery of the snapshot directory with the defrag names split off. -/
module

public import Proof.os.CreateTempAttempt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapNames
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataTouchM
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmp

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Fs backend

/-- This invariant can be opened both during exclusive create and
inside the snapshot directory's crash proof. -/
def defragTmpN : Namespace := nroot .@ "defrag_tmp"

theorem defragTmpN_au : (↑defragTmpN : CoPset) ⊆ osAuMask := by
  unfold osAuMask defragTmpN osN osShN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  exact ⟨⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide : "defrag_tmp" ≠ "osfs") p ⟨hp, h⟩⟩,
    fun h => ndot_ne_disjoint nroot (by decide : "defrag_tmp" ≠ "osfsShared") p ⟨hp, h⟩⟩

theorem defragTmpN_snap : (↑defragTmpN : CoPset) ⊆ ⊤ \ ↑snapDirN := by
  unfold defragTmpN snapDirN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide : "defrag_tmp" ≠ "rafthttp_snap_dir") p ⟨hp, h⟩⟩

theorem defragTmpN_shared : (↑osShN : CoPset) ⊆ (⊤ \ ↑snapDirN) \ ↑defragTmpN := by
  unfold osShN snapDirN defragTmpN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  exact ⟨⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide : "osfsShared" ≠ "rafthttp_snap_dir") p ⟨hp, h⟩⟩,
    fun h => ndot_ne_disjoint nroot (by decide : "osfsShared" ≠ "defrag_tmp") p ⟨hp, h⟩⟩

section pure
variable [GooseExts]

def otherSnapNames : NameSet := (NameSet.except snap.snapDirNames).diff defragTmpList

omit [GooseExts] in
theorem defragTmp_props {b : GoString} (hb : b ∈ defragTmpList) :
    b ∉ snap.snapDirNames ∧ b ≠ go!".touch" ∧ b.length ≤ 255 := by
  obtain ⟨k, -, rfl⟩ := (mem_defragTmpList b).mp hb
  refine ⟨fun he => bootSnap.snapDirNames_not_dbtmp he ⟨go!"." ++ decStr k, rfl⟩, ?_, ?_⟩
  · simp
  · have hl := internal.strconv.fmtUint10_length_le (W64 k)
    rw [List.length_append]
    change 7 + (internal.strconv.fmtUint (W64 k) (W64 10)).length ≤ 255
    omega

omit [GooseExts] in
theorem defragTmp_inter :
    (NameSet.except snap.snapDirNames).inter defragTmpList = .only defragTmpList := by
  unfold NameSet.inter
  exact congrArg NameSet.only (List.filter_eq_self.mpr fun _ hb => decide_eq_true (defragTmp_props hb).1)

/-- The two properties of snapDirOwnAt, restricted to a set of names.
A regular file left by an interrupted copy is allowed. -/
def snapNamesSafe (J : Ino) (N : NameSet) (h : NamesH) (n : Nat) : Prop :=
  ∀ b, N.Mem b → CrashLeaves h J b (fun v =>
    (b ≠ go!".touch" → ∀ i : Ino, v ≠ some (.dir i)) ∧ (v ≠ none → b.length ≤ 255)) n

theorem snapNamesSafe_restrict {J : Ino} {N M : NameSet} {h : NamesH} {n : Nat}
    (hs : snapNamesSafe J N h n) (hm : ∀ b, M.Mem b → N.Mem b) :
    snapNamesSafe J M (h.restrict J M) n := by
  intro b hb K hK
  let K' := fun x => K x ∨ x < n
  have he := valAfter_congr_ents (h.restrict J M) J K K' b
    (fun xe hx => ⟨Or.inl, fun ha => ha.elim id (hK xe hx)⟩)
  rw [he, NamesH.valAfter_restrict h J M K' b hb]
  exact hs b (hm b hb) K' (fun _ _ => Or.inr)

/-- A create, unlink or the source side of a rename can only replace a
temporary name by a regular file or absence. The previous outcome is
still allowed if the filesystem loses the operation. -/
theorem defragTmp_log {J : Ino} {b : GoString} {h : NamesH} {n : Nat}
    (hb : b ∈ defragTmpList) (hs : snapNamesSafe J (.only [b]) h n)
    (x : Nat) (e : Fs.LogEntry) (c : Ents) (hc : ∀ i : Ino, c !! b ≠ some (.dir i)) :
    snapNamesSafe J (.only [b]) (h.log x e c) n := by
  intro a ha K hK
  obtain rfl : a = b := List.mem_singleton.mp ha
  rcases Robust.valAfter_log_or h J K a x e c with hv | hv
  · rw [hv]
    exact hs a ha K (fun xe hx => hK xe (List.mem_append_left _ hx))
  · rw [hv]
    exact ⟨fun _ => hc, fun _ => (defragTmp_props hb).2.2⟩

/-- Transfer a crash guarantee from one side of a merge. Only entries
in the common restriction are relevant to that side's names. -/
private theorem snapNamesSafe_transfer {J : Ino} {N : NameSet} {h h' : NamesH} {n n' : Nat}
    (hs : snapNamesSafe J N h n) (he : h'.restrict J N = h.restrict J N) (hn : n ≤ n') :
    snapNamesSafe J N h' n' := by
  have hs' := snapNamesSafe_restrict (M := N) hs (fun _ => id)
  rw [← he] at hs'
  intro b hb K hk
  rw [← NamesH.valAfter_restrict h' J N K b hb]
  apply hs' b hb K
  intro xe hx hl
  obtain ⟨c, hm⟩ := NamesH.restrict_ents_idx hx
  exact hk (xe.1, xe.2.1, c) hm (Nat.lt_of_lt_of_le hl hn)

end pure

section claim
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]

/-- A claim on a part of the directory, together with its own committed
bound. Crash recovery can use any positive share of the claim. -/
def snapPart (L : GooseLocalGS GF) (J : Ino) (N : NameSet) (q : Qp) (h : NamesH) : IProp GF :=
  iprop(osNames (L := L) J N (.own q) h ∗
    ∃ n : Nat, osCommitLb (L := L) n ∗ ⌜snapNamesSafe J N h n⌝)

omit G in
theorem snapPart_half (L : GooseLocalGS GF) (J : Ino) (N : NameSet) (h : NamesH) :
    snapPart L J N 1 h ⊢ snapPart L J N (1 : Qp).half h ∗ snapPart L J N (1 : Qp).half h := by
  unfold snapPart
  iintro ⟨Hn, %n, #Hlb, %hs⟩
  have hfrac := (osNames_frac (L := L) J N (1 : Qp).half (1 : Qp).half h).1
  rw [Qp.half_add_half] at hfrac
  icases hfrac $$ Hn with ⟨Hl, Hr⟩
  iframe Hl Hr
  isplitr <;> iexists n <;> iframe Hlb <;> ipureintro <;> exact hs

/-- Carve at the point where the snapshotter owns the whole claim.
The path and call permissions can be shared before the cell is published. -/
theorem defragTmp_carve [go.BasicIntoValInj] (L : GooseLocalGS GF) (sd : GoString) (J : Ino)
    (h : NamesH) (ne : FsNoErrAll) (E : CoPset) (hE : ↑osShN ⊆ E) :
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    snap.snapDirOwnAt (snap.snapDBPath sd) J h ⊢
      |={E}=> ∃ (R : Roots) (q qc : Qp), osInv ∗ osSharedInv R ∗
        osPathS R sd (.own q) J ∗ osCallPerm (callKey R sd) qc ∗
        snapPart L J otherSnapNames 1 (h.restrict J otherSnapNames) ∗
        snapPart L J (.only defragTmpList) 1 (h.restrict J (.only defragTmpList)) := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  have hfs := theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := ne)
  unfold snap.snapDirOwnAt
  rw [onFs_some hfs]
  iintro ⟨%d, %R, %q, %qc, %n, %hp, #Hos, #Hsi, Hp, Hc, Hn, #Hlb, %hnd, %hshort⟩
  have hd : sd = d := List.append_cancel_right (congrFun hp 0)
  subst d
  have hs : snapNamesSafe J (.except snap.snapDirNames) h n :=
    fun b hb K hk => ⟨fun ht => hnd b hb ht K hk, hshort b hb K hk⟩
  imod osNames_split R J _ defragTmpList h hE $$ Hsi Hn with ⟨Ht, Hr⟩
  isimp only [defragTmp_inter] at Ht
  imodintro
  iexists R, q, qc
  unfold snapPart otherSnapNames
  iframe Hos Hsi Hp Hc Ht Hr
  isplitr
  · iexists n; iframe Hlb
    ipureintro
    exact snapNamesSafe_restrict hs (fun b hb => ((NameSet.mem_diff _ _ b).mp hb).1)
  · iexists n; iframe Hlb
    ipureintro
    exact snapNamesSafe_restrict hs (fun _ hb => (defragTmp_props hb).1)

/-- Each part can be checked against the same post-crash tree without
taking the code share. Both claims are returned to their old invariants. -/
theorem snapPart_crash [go.BasicIntoValInj] (Q : OsState → OsState → Prop)
    (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool) (V : Hist) (R : Roots)
    (J : Ino) (N : NameSet) (q : Qp) (h : NamesH) (E : CoPset) (hE : ↑osShN ⊆ E) :
    osSharedInv (L := L) R ∗ snapPart L J N q h ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V ⊢
      |={E}=> snapPart L J N q h ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V ∗
        ⌜∀ b, N.Mem b →
          (b ≠ go!".touch" → ∀ i : Ino, V.now.entry J b ≠ some (.dir i)) ∧
          (V.now.entry J b ≠ none → b.length ≤ 255)⌝ := by
  unfold snapPart
  iintro ⟨#Hsi, ⟨Hn, %n, #Hlb, %hs⟩, Hr⟩
  imod crashRest_region' Q L L' D tt V R [((J, N, h), DFrac.own q)] n E hE
    $$ Hsi Hr [Hn] Hlb with ⟨%hcr, Hr, Hcl⟩
  · unfold osClaims; iapply BigSepL.bigSepL_singleton.2; iexact Hn
  unfold osClaims
  icases BigSepL.bigSepL_singleton.1 $$ Hcl with Hn
  imodintro
  iframe Hr Hn
  isplitr
  · iexists n; iframe Hlb; ipureintro; exact hs
  ipureintro
  intro b hb
  obtain ⟨K, -, hK, hv⟩ := hcr
  have hm : ((J, N, h) : Claim) ∈ [((J, N, h), DFrac.own q)].map (·.1) := by simp
  rw [hv _ hm b hb]
  exact hs b hb K (fun xe hx hl => hK _ hm xe.1 xe.2.1 xe.2.2 hx hl)

/-- At most one temporary name is being used by the serialized defrag.
Keep the complement in the crash row during the attempt and copy. -/
def tmpContents (L : GooseLocalGS GF) (J : Ino) : Option (GoString × NamesH) → IProp GF
  | none => iprop(∃ h : NamesH, snapPart L J (.only defragTmpList) 1 h)
  | some (b, h) => iprop(⌜b ∈ defragTmpList⌝ ∗ snapPart L J (.only [b]) (1 : Qp).half h ∗
      ∃ k : NamesH, snapPart L J ((NameSet.only defragTmpList).diff [b]) 1 k)

def tmpRow (L : GooseLocalGS GF) (J : Ino) (γ : GName) : IProp GF :=
  iprop(∃ st : Option (GoString × NamesH), ghostVar γ (1 : Qp).half st ∗ tmpContents L J st)

instance tmpRow_timeless (L : GooseLocalGS GF) (J : Ino) (γ : GName) :
    Timeless (tmpRow L J γ) := by
  haveI : ∀ st, Timeless (tmpContents L J st) := by
    rintro (_ | ⟨b, h⟩) <;> simp only [tmpContents, snapPart] <;> infer_instance
  unfold tmpRow; infer_instance

/-- A crash during a copy uses the two claims directly. In particular,
recovery does not need the code share to merge them first. -/
theorem tmpRow_crash [go.BasicIntoValInj] (Q : OsState → OsState → Prop)
    (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool) (V : Hist) (R : Roots)
    (J : Ino) (γ : GName) (E : CoPset) (hE : ↑osShN ⊆ E) :
    osSharedInv (L := L) R ∗ tmpRow L J γ ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V ⊢
      |={E}=> tmpRow L J γ ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V ∗
        ⌜∀ b ∈ defragTmpList,
          (b ≠ go!".touch" → ∀ i : Ino, V.now.entry J b ≠ some (.dir i)) ∧
          (V.now.entry J b ≠ none → b.length ≤ 255)⌝ := by
  unfold tmpRow
  iintro ⟨#Hsi, ⟨%st, Hg, Ht⟩, Hcr⟩
  rcases st with _ | ⟨b, h⟩
  · isimp only [tmpContents] at Ht
    icases Ht with ⟨%h, Hp⟩
    imod snapPart_crash Q L L' D tt V R J _ 1 h E hE $$ [$Hsi $Hp $Hcr] with ⟨Hp, Hcr, %hs⟩
    imodintro
    iframe Hcr
    isplitl [Hg Hp]
    · iexists none; iframe Hg; isimp only [tmpContents]; iexists h; iexact Hp
    ipureintro; exact hs
  isimp only [tmpContents] at Ht
  icases Ht with ⟨%hb, Hp, %k, Hk⟩
  imod snapPart_crash Q L L' D tt V R J _ _ h E hE $$ [$Hsi $Hp $Hcr] with ⟨Hp, Hcr, %hs⟩
  imod snapPart_crash Q L L' D tt V R J _ 1 k E hE $$ [$Hsi $Hk $Hcr] with ⟨Hk, Hcr, %hk⟩
  imodintro
  iframe Hcr
  isplitl [Hg Hp Hk]
  · iexists some (b, h); iframe Hg; isimp only [tmpContents]; iframe Hp
    isplitr; · ipureintro; exact hb
    iexists k; iexact Hk
  ipureintro
  intro a ha
  rcases (os.nameSet_merge_single (.only defragTmpList) b hb a).mp ha with hm | hm
  · exact hs a hm
  · exact hk a hm

/-- The member may install this crash reader before releasing the cell.
Opening the temporary-name invariant costs no second credit and needs
neither the cell's ticket nor the interrupted thread's file share. -/
theorem defragTmp_read [go.BasicIntoValInj] (Q : OsState → OsState → Prop)
    (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool) (V : Hist) (R : Roots)
    (J : Ino) (γ : GName) (N : Namespace) (E : CoPset) (hN : ↑N ⊆ E)
    (hdis : ↑osShN ⊆ E \ ↑N) :
    inv N (tmpRow L J γ) ⊢ snapCrash.tmpRead Q L L' D tt V R J E := by
  unfold snapCrash.tmpRead
  iintro #Hi #Hsi Hcr
  imod inv_acc hN $$ Hi with ⟨Hrow, Hclose⟩
  imod Hrow with Hrow
  imod tmpRow_crash Q L L' D tt V R J γ _ hdis $$ [$Hsi $Hrow $Hcr] with ⟨Hrow, Hcr, %hs⟩
  imod Hclose $$ [Hrow] with -
  · inext; iexact Hrow
  imodintro
  iframe Hcr
  ipureintro; exact hs

/-- Bind the crash reader to the member's directory. The retained path
is checked against the snapshotter's path using the old roots. -/
theorem defragTmp_access [go.BasicIntoValInj] [GoLocalContext] [go.Semantics]
    (L : GooseLocalGS GF) (R0 : Roots) (sd : GoString) (J0 : Ino) (q : DFrac)
    (γ : GName) (N : Namespace) (ne : FsNoErrAll)
    (hN : ↑N ⊆ (⊤ : CoPset) \ ↑snapDirN) (hdis : ↑osShN ⊆ ((⊤ : CoPset) \ ↑snapDirN) \ ↑N) :
    osSharedInv (L := L) R0 ∗ osPathS (L := L) R0 sd q J0 ∗ inv N (tmpRow L J0 γ) ⊢
      snapCrash.tmpAccess L sd := by
  have hfs := theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := ne)
  unfold snapCrash.tmpAccess
  rw [onFs_some hfs]
  iintro ⟨#Hsh0, Hp0, #Hi⟩ %Q %L' %D %tt %V %R %J Hp
  iunfold snapCrash.tmpRead
  iintro #Hsh Hcr
  imod snapCrash.crashRest_roots Q L L' D tt V R R0 _ snapCrash.osShN_snapDirN
      $$ Hsh Hsh0 Hcr with ⟨%he, Hcr⟩
  subst R0
  ihave %hj := osPathS_agree (L := L) R sd q DFrac.discard J0 J $$ Hp0 Hp
  subst J0
  ihave Hr := defragTmp_read Q L L' D tt V R J γ N _ hN hdis $$ Hi
  iunfold snapCrash.tmpRead at Hr
  iapply Hr $$ Hsh Hcr


/-- Until cleanup finishes, the prefix still owns the entire directory.
The pending marker and the published marker have different values so
that even a fractional pending share excludes publication. -/
def tmpGate (L : GooseLocalGS GF) (J : Ino) (γl γ : GName) : IProp GF :=
  iprop(dghostVar γl (.own (1 : Qp).half) false ∨
    dghostVar γl .discard true ∗ tmpRow L J γ)

instance tmpGate_timeless (L : GooseLocalGS GF) (J : Ino) (γl γ : GName) :
    Timeless (tmpGate L J γl γ) := by unfold tmpGate; infer_instance

omit Of in
theorem tmpGate_alloc (L : GooseLocalGS GF) (J : Ino) (γl : GName) (N : Namespace) (E : CoPset) :
    dghostVar (GF := GF) γl (.own 1) false ⊢ |={E}=> ∃ γ : GName,
      inv N (tmpGate L J γl γ) ∗ dghostVar γl (.own (1 : Qp).half) false ∗
      ghostVar γ 1 (none : Option (GoString × NamesH)) := by
  iintro Hl
  have hf := (dghostVar_fractional (GF := GF) γl false).fractional (1 : Qp).half (1 : Qp).half |>.1
  rw [Qp.half_add_half] at hf
  icases hf $$ Hl with ⟨Hl, Hl'⟩
  imod ghostVar_alloc (none : Option (GoString × NamesH)) with ⟨%γ, Hg⟩
  imod inv_alloc N E (tmpGate L J γl γ) $$ [Hl] with #Hi
  · inext; iunfold tmpGate; ileft; iexact Hl
  imodintro; iexists γ; iframe Hi Hl' Hg

omit Of in
theorem tmpGate_open (L : GooseLocalGS GF) (J : Ino) (γl γ : GName) (N : Namespace)
    (E : CoPset) (hN : ↑N ⊆ E) (h : NamesH) :
    inv N (tmpGate L J γl γ) ∗ dghostVar γl (.own (1 : Qp).half) false ∗
      ghostVar γ 1 (none : Option (GoString × NamesH)) ∗ snapPart L J (.only defragTmpList) 1 h ⊢
      |={E}=> dghostVar γl .discard true ∗ ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)) := by
  iintro ⟨#Hi, Hl, Hg, Ht⟩
  imod inv_acc hN $$ Hi with ⟨Ha, Hclose⟩
  imod Ha with Ha
  iunfold tmpGate at Ha
  icases Ha with (Hl' | ⟨#Ho, -⟩)
  rotate_left
  · ihave %he := dghostVar_agree γl false (.own (1 : Qp).half) true .discard $$ Hl Ho
    cases he
  have hf := (dghostVar_fractional (GF := GF) γl false).fractional (1 : Qp).half (1 : Qp).half |>.2
  rw [Qp.half_add_half] at hf
  ihave Hl := hf $$ [$Hl $Hl']
  imod dghostVar_update true γl false $$ Hl with Hl
  imod dghostVar_persist γl 1 true $$ Hl with #Ho
  icases (ghostVar_split_half γ 1 _).1 $$ Hg with ⟨Hg, Hg'⟩
  imod Hclose $$ [Hg' Ht] with -
  · inext; iunfold tmpGate; iright; iframe Ho
    iunfold tmpRow; iexists none; iframe Hg'
    isimp only [tmpContents]; iexists h; iexact Ht
  imodintro; iframe Ho Hg

omit Of in
/-- The published marker lets code and the crash reader use exactly
the same invariant as if there had been no pinned prefix. -/
theorem tmpGate_active (L : GooseLocalGS GF) (J : Ino) (γl γ : GName) (N : Namespace) :
    inv N (tmpGate L J γl γ) ∗ dghostVar γl .discard true ⊢ inv N (tmpRow L J γ) := by
  iintro ⟨#Hi, #Ho⟩
  iapply inv_iff $$ Hi
  inext; imodintro
  unfold tmpGate
  isplit
  · iintro (Hl | ⟨-, Ht⟩)
    · ihave %he := dghostVar_agree γl false (.own (1 : Qp).half) true .discard $$ Hl Ho
      cases he
    iexact Ht
  iintro Ht; iright; iframe Ho Ht

/-- A crash client can register this implication while cleanup is still
pinned. The open marker activates it without taking the cell ticket. -/
theorem tmpGate_access [go.BasicIntoValInj] [GoLocalContext] [go.Semantics]
    (L : GooseLocalGS GF) (R : Roots) (sd : GoString) (J : Ino) (q : DFrac)
    (γl γ : GName) (N : Namespace) (ne : FsNoErrAll)
    (hN : ↑N ⊆ (⊤ : CoPset) \ ↑snapDirN) (hdis : ↑osShN ⊆ ((⊤ : CoPset) \ ↑snapDirN) \ ↑N) :
    osSharedInv (L := L) R ∗ osPathS (L := L) R sd q J ∗ inv N (tmpGate L J γl γ) ⊢
      dghostVar γl .discard true -∗ snapCrash.tmpAccess L sd := by
  iintro ⟨#Hsh, Hp, #Hi⟩ #Ho
  ihave #Hrow := tmpGate_active L J γl γ N $$ [$Hi $Ho]
  iapply defragTmp_access L R sd J q γ N ne hN hdis $$ [$Hsh $Hp $Hrow]

/-- The crash arm returns a usable CreateTemp ticket. The names themselves
stay in the invariant from the instant the prefix publishes the directory. -/
def tmpCell (L : GooseLocalGS GF) (sd : GoString) : IProp GF :=
  iprop(∃ (R : Roots) (q qc : Qp) (J : Ino) (γ : GName),
    osInv (L := L) ∗ osSharedInv (L := L) R ∗ osPathS (L := L) R sd (.own q) J ∗
    osCallPerm (L := L) (callKey R sd) qc ∗ inv defragTmpN (tmpRow L J γ) ∗
    ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)))

/-- The prefix can change the history as it cleans up. It supplies the
final names at its pinned inode to the continuation exactly once. -/
def tmpPublish (L : GooseLocalGS GF) (sd : GoString) (J : Ino) (γl : GName) : IProp GF :=
  iprop(∀ (E : CoPset) (h : NamesH), ⌜↑defragTmpN ⊆ E⌝ -∗
    ⌜↑osShN ⊆ E⌝ -∗ dghostVar γl (.own (1 : Qp).half) false -∗
    snapPart L J (.except snap.snapDirNames) 1 h ={E}=∗
      dghostVar γl .discard true ∗ tmpCell L sd ∗
      snapPart L J otherSnapNames 1 (h.restrict J otherSnapNames))

/-- Register the reader before cleanup. Split off path and call shares
at the allocation site, leaving the rest for the snapshot directory.
Publication consumes the final temporary names and returns only the
capability needed for the first attempt. -/
theorem tmpGate_prepare [go.BasicIntoValInj] [GoLocalContext] [go.Semantics]
    (L : GooseLocalGS GF) (R : Roots) (sd : GoString) (J : Ino) (q qc : Qp)
    (γl : GName) (ne : FsNoErrAll) (E : CoPset) :
    osInv (L := L) ∗ osSharedInv (L := L) R ∗ osPathS (L := L) R sd (.own q) J ∗
      osCallPerm (L := L) (callKey R sd) qc ∗ dghostVar γl (.own 1) false ⊢ |={E}=>
      osPathS (L := L) R sd (.own q.half) J ∗ osCallPerm (L := L) (callKey R sd) qc.half ∗
      □ (dghostVar γl .discard true -∗ snapCrash.tmpAccess L sd) ∗
      dghostVar γl (.own (1 : Qp).half) false ∗ tmpPublish L sd J γl := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  iintro ⟨#Hos, #Hsh, Hp, Hc, Hl⟩
  imod tmpGate_alloc L J γl defragTmpN E $$ Hl with ⟨%γ, #Hi, Hl, Hg⟩
  have hp := (osPathS_frac (L := L) R sd q.half q.half J).1
  have hc := (osCallPerm_split (L := L) (callKey R sd) qc.half qc.half).1
  rw [Qp.half_add_half] at hp hc
  icases hp $$ Hp with ⟨Hp, Hp'⟩
  icases hc $$ Hc with ⟨Hc, Hc'⟩
  have hp' := (osPathS_frac (L := L) R sd q.half.half q.half.half J).1
  rw [Qp.half_add_half] at hp'
  icases hp' $$ Hp' with ⟨Hp', Hread⟩
  imod osPathS_persist (L := L) R sd _ J $$ Hread with #Hread
  imodintro; iframe Hp Hc Hl
  isplitr
  · iintro !>
    iapply tmpGate_access L R sd J .discard γl γ defragTmpN ne defragTmpN_snap defragTmpN_shared
      $$ [$Hsh $Hread $Hi]
  iunfold tmpPublish
  iintro %F %h %hF %hsh Hl Hnames
  iunfold snapPart at Hnames
  icases Hnames with ⟨Hn, %n, #Hlb, %hs⟩
  imod osNames_split R J _ defragTmpList h hsh $$ Hsh Hn with ⟨Ht, Hr⟩
  isimp only [defragTmp_inter] at Ht
  imod tmpGate_open L J γl γ defragTmpN F hF (h.restrict J (.only defragTmpList))
      $$ [$Hi $Hl $Hg Ht] with ⟨#Ho, Hticket⟩
  · iunfold snapPart; iframe Ht; iexists n; iframe Hlb
    ipureintro; exact snapNamesSafe_restrict hs (fun _ hb => (defragTmp_props hb).1)
  ihave #Hrow := tmpGate_active L J γl γ defragTmpN $$ [$Hi $Ho]
  imodintro; iframe Ho
  isplitr [Hr]
  rotate_left
  · unfold snapPart otherSnapNames; iframe Hr; iexists n; iframe Hlb
    ipureintro; exact snapNamesSafe_restrict hs (fun b hb => ((NameSet.mem_diff _ _ b).mp hb).1)
  iunfold tmpCell
  iexists R, q.half.half, qc.half, J, γ
  iframe Hos Hsh Hp' Hc' Hrow Hticket

/-- The agreed snapshot arms expressed using the underlying directory
fields, so that publication can be checked independently of the producer. -/
def tmpDirArms [GoLocalContext] [go.Semantics] (L : GooseLocalGS GF) (sd : GoString)
    (γl γh : GName) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  iprop(∃ (J : Ino) (h : NamesH),
    (snap.snapDirOwnAt (snap.snapDBPath sd) J h ∗ ghostVar γh (1 : Qp).half (J, h)) ∨
    (onFs (snapCrash.dirFields L (snap.snapDirNames ++ defragTmpList) sd J h) ∗
      dghostVar γl .discard true))

/-- Release the cleanup pin without a later credit. Only the timeless
name claim crosses the later. The snapshot body, path and call permissions
stay under it until the complement is put back. -/
theorem tmpGate_release [GoLocalContext] [go.Semantics] [go.BasicIntoValInj]
    (L : GooseLocalGS GF) (sd : GoString) (γl γh : GName) (Body : IProp GF)
    (J : Ino) (h : NamesH) (ne : FsNoErrAll) (E : CoPset) (hE : ↑snapDirN ⊆ E)
    (hN : ↑defragTmpN ⊆ E \ ↑snapDirN) (hS : ↑osShN ⊆ E \ ↑snapDirN) :
    inv snapDirN iprop(tmpDirArms L sd γl γh ∗ Body) ∗
      ghostVar γh (1 : Qp).half (J, h) ∗ dghostVar γl (.own (1 : Qp).half) false ∗
      tmpPublish L sd J γl ⊢ |={E}=> dghostVar γl .discard true ∗ tmpCell L sd := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  have hfs := theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := ne)
  iintro ⟨#Hi, Hpin, Hl, Hpub⟩
  imod inv_acc hE $$ Hi with ⟨Hin, Hclose⟩
  ihave Hcut : ▷ (dghostVar γl .discard true ∨
      (snapPart L J (.except snap.snapDirNames) 1 h ∗
      (dghostVar γl .discard true -∗ snapPart L J otherSnapNames 1 (h.restrict J otherSnapNames) -∗
         (tmpDirArms L sd γl γh ∗ Body)))) $$ [Hin Hpin]
  · inext
    iunfold tmpDirArms at Hin
    icases Hin with ⟨⟨%J', %h', Hdir⟩, Hbody⟩
    icases Hdir with (⟨Hd, Hpin'⟩ | ⟨-, #Ho⟩)
    rotate_left
    · ileft; iexact Ho
    ihave %he := ghostVar_agree _ _ _ _ _ $$ Hpin Hpin'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    iright
    iunfold snap.snapDirOwnAt at Hd
    isimp only [onFs_some hfs] at Hd
    icases Hd with ⟨%d, %R, %q, %qc, %n, %hp, #Hos, #Hsi, Hp, Hc, Hn, #Hlb, %hnd, %hshort⟩
    isplitl [Hn]
    · iunfold snapPart; iframe Hn; iexists n; iframe Hlb
      ipureintro; exact fun b hb K hk => ⟨fun ht => hnd b hb ht K hk, hshort b hb K hk⟩
    iintro #Ho Hr
    iunfold tmpDirArms
    iframe Hbody
    iexists J, h.restrict J otherSnapNames
    iright; iframe Ho
    iunfold snapPart at Hr
    icases Hr with ⟨Hr, %nr, #Hlbr, %hs⟩
    simp only [snapCrash.dirFields, onFs_some hfs]
    iexists d, R, q, qc, nr
    iframe Hos Hsi Hp Hc Hlbr
    isplitr; · ipureintro; exact hp
    isplitl [Hr]; · iExactEq Hr; rfl
    ipureintro
    exact ⟨fun b hb ht K hk => (hs b hb K hk).1 ht, fun b hb K hk => (hs b hb K hk).2⟩
  icases later_or.1 $$ Hcut with ( >Ho | Hcut )
  · ihave %he := dghostVar_agree γl false (.own (1 : Qp).half) true .discard $$ Hl Ho
    cases he
  icases later_sep.1 $$ Hcut with ⟨Hnames, Hback⟩
  haveI : Timeless (snapPart L J (.except snap.snapDirNames) 1 h) := by unfold snapPart; infer_instance
  imod Hnames with Hnames
  iunfold tmpPublish at Hpub
  imod Hpub $$ %_ %h %hN %hS Hl Hnames with ⟨#Ho, Hcell, Hr⟩
  imod Hclose $$ [Hback Hr] with -
  · inext; iapply Hback $$ Ho Hr
  imodintro; iframe Ho Hcell

/-- Recover the ordinary snapshot directory from independently updated
claims. The new generation already has the raw claim on the entire
directory. The old shares prove the missing facts about its contents. -/
theorem defragTmp_crash [GoLocalContext] [go.Semantics] [go.BasicIntoValInj] (Q : OsState → OsState → Prop)
    (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool) (V : Hist) (R : Roots)
    (sd : GoString) (J : Ino) (qr : Qp) (hr : NamesH) (γ : GName)
    (ne : FsNoErrAll) (hv : V.2 = []) (E : CoPset) (hE : ↑osShN ⊆ E) :
    osSharedInv (L := L) R ∗ snapPart L J otherSnapNames qr hr ∗
      tmpRow L J γ ∗
      snap.snapDirOwnRaw (hG := ⟨G, L'⟩) sd J V ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V ⊢
      |={E}=> snapPart L J otherSnapNames qr hr ∗ tmpRow L J γ ∗
        snap.snapDirOwnAt (hG := ⟨G, L'⟩) (snap.snapDBPath sd) J (namesOf V J (.except snap.snapDirNames)) ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V := by
  have hfs := theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := ne)
  simp only [snap.snapDirOwnRaw, snap.snapDirOwnAt, onFs_some hfs]
  iintro ⟨#Hsi, Hr, Ht, ⟨%R', %q, %qc, #Hos, #Hsi', Hp, Hc, Hn⟩, Hcr⟩
  imod snapPart_crash Q L L' D tt V R J _ qr hr E hE $$ [$Hsi $Hr $Hcr] with ⟨Hr, Hcr, %hsr⟩
  imod tmpRow_crash Q L L' D tt V R J γ E hE $$ [$Hsi $Ht $Hcr] with ⟨Ht, Hcr, %hst⟩
  imod (osCommitLb_zero (L := L')) with #H0
  imodintro
  iframe Hr Ht Hcr
  iexists sd, R', q, qc, 0
  iframe Hos Hsi' Hp Hc Hn H0
  ipureintro
  have hs : snapNamesSafe J (.except snap.snapDirNames) (namesOf V J (.except snap.snapDirNames)) 0 := by
    intro b hb K _
    rw [snapCrash.namesOf_nil_valAfterN V hv J _ b hb K]
    by_cases hm : b ∈ defragTmpList
    · exact hst b hm
    · exact hsr b ((NameSet.mem_diff _ _ b).mpr ⟨hb, hm⟩)
  exact ⟨rfl, fun b hb hne K hk => (hs b hb K hk).1 hne, fun b hb K hk => (hs b hb K hk).2⟩

/-- Reinsert a name after unlink or rename, even when another operation
has changed the remaining claim. Keep the later of the two bounds. -/
theorem snapPart_merge [go.BasicIntoValInj] (L : GooseLocalGS GF) (R : Roots)
    (J : Ino) (N M U : NameSet) (h k : NamesH) (E : CoPset) (hE : ↑osShN ⊆ E)
    (hu : ∀ b, U.Mem b ↔ N.Mem b ∨ M.Mem b) :
    osSharedInv (L := L) R ∗ snapPart L J N 1 h ∗ snapPart L J M 1 k ⊢
      |={E}=> ∃ l : NamesH, snapPart L J U 1 l ∗
        ⌜l.restrict J N = h.restrict J N ∧ l.restrict J M = k.restrict J M ∧ l.next = max h.next k.next⌝ := by
  unfold snapPart
  iintro ⟨#Hsi, ⟨Hn, %x, #Hx, %hs⟩, Hm, %y, #Hy, %ht⟩
  imod osNames_merge R J N M U h k hu hE $$ Hsi Hn Hm with ⟨%l, Hl, %he⟩
  imodintro
  iexists l
  iframe Hl
  isplitr
  · iexists max x y
    isplitr
    · rcases Nat.le_total x y with hxy | hyx
      · rw [Nat.max_eq_right hxy]; iexact Hy
      · rw [Nat.max_eq_left hyx]; iexact Hx
    ipureintro
    intro b hb
    rcases (hu b).mp hb with hb | hb
    · exact snapNamesSafe_transfer hs he.1 (Nat.le_max_left x y) b hb
    · exact snapNamesSafe_transfer ht he.2.1 (Nat.le_max_right x y) b hb
  ipureintro; exact he

/-- The existing backend expects the full temporary-name claim. Share
the path and call permission with the snapshotter, which retains the
complement. This is the handoff for plain mode. -/
theorem defragTmp_plain [go.BasicIntoValInj] [GoLocalContext] [go.Semantics] (L : GooseLocalGS GF)
    (sd : GoString) (J : Ino) (h : NamesH) (ne : FsNoErrAll) (E : CoPset) (hE : ↑osShN ⊆ E) :
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    snap.snapDirOwnAt (snap.snapDBPath sd) J h ⊢
      |={E}=> dfgDir (child sd go!"db") J (h.restrict J (.only defragTmpList)) ∗
        ∃ (R : Roots) (q qc : Qp), osInv ∗ osSharedInv R ∗
          osPathS R sd (.own q) J ∗ osCallPerm (callKey R sd) qc ∗
          snapPart L J otherSnapNames 1 (h.restrict J otherSnapNames) := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  have hfs := theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := ne)
  iintro Hown
  imod defragTmp_carve L sd J h ne E hE $$ Hown with ⟨%R, %q, %qc, #Hos, #Hsi, Hp, Hc, Hr, Ht⟩
  irevert Hp Hc
  rw [← Qp.half_add_half q, ← Qp.half_add_half qc]
  iintro Hp Hc
  icases (osPathS_frac R sd q.half q.half J).1 $$ Hp with ⟨Hp, Hp'⟩
  icases (osCallPerm_split (callKey R sd) qc.half qc.half).1 $$ Hc with ⟨Hc, Hc'⟩
  imodintro
  isplitl [Hp Hc Ht]
  · iunfold snapPart at Ht
    icases Ht with ⟨Ht, -⟩
    have hnil : (NameSet.only defragTmpList).diff [] = .only defragTmpList := by
      unfold NameSet.diff
      exact congrArg NameSet.only (List.filter_eq_self.mpr fun _ _ => by simp)
    simp only [dfgDir, onFs_some hfs, tmpNames, hnil]
    iexists R, sd, go!"db", q.half, qc.half
    iframe Hos Hsi Hp Hc Ht
    ipureintro; exact ⟨rfl, bootSnap.nameOk_db⟩
  iexists R, q.half, qc.half
  iframe Hos Hsi Hp' Hc' Hr

/-- Prepare an exclusive-create attempt before opening the OS atomic
update. Only the chosen name needs to be shared with the code. -/
theorem defragTmp_take [go.BasicIntoValInj] (L : GooseLocalGS GF) (R : Roots) (J : Ino)
    (h : NamesH) (b : GoString) (hb : b ∈ defragTmpList) (E : CoPset) (hE : ↑osShN ⊆ E) :
    let N := NameSet.only defragTmpList
    let k := h.restrict J (N.inter [b])
    osSharedInv (L := L) R ∗ snapPart L J N 1 h ⊢
      |={E}=> osNames (L := L) J (.only [b]) (.own (1 : Qp).half) k ∗
        snapPart L J (.only [b]) (1 : Qp).half k ∗
        snapPart L J (N.diff [b]) 1 (h.restrict J (N.diff [b])) := by
  intro N k
  unfold snapPart
  iintro ⟨#Hsi, Hn, %n, #Hlb, %hs⟩
  have he := os.nameSet_inter_single_same N b hb
  imod osNames_split R J N [b] h hE $$ Hsi Hn with ⟨Hb, Hr⟩
  imod osNames_rekey R J _ (.only [b]) k he hE $$ Hsi Hb with Hb
  have hfrac := (osNames_frac (L := L) J (.only [b]) (1 : Qp).half (1 : Qp).half k).1
  rw [Qp.half_add_half] at hfrac
  icases hfrac $$ Hb with ⟨Hb, Hb'⟩
  imodintro
  iframe Hb Hb' Hr
  isplitr
  · iexists n; iframe Hlb
    ipureintro
    intro a ha
    exact snapNamesSafe_restrict (M := N.inter [b]) hs
      (fun a hm => ((NameSet.mem_inter _ _ a).mp hm).1) a ((he a).mpr ha)
  · iexists n; iframe Hlb
    ipureintro
    exact snapNamesSafe_restrict hs (fun a hm => ((NameSet.mem_diff _ _ a).mp hm).1)

def tmpAfter (J : Ino) (b : GoString) (h : NamesH) : Option (Nat × Nat × Ino) → NamesH
  | none => h
  | some (x, s, i) => h.log x (crEnt J b i s) (<[b := .file i]> h.cur)

omit Of in
/-- The other half of OpenFile's crOut restores crash safety on success,
collision or error. The file metadata remains available to the caller. -/
theorem defragTmp_create [go.BasicIntoValInj] [GoLocalContext] [go.Semantics] [os.Assumptions]
    (L : GooseLocalGS GF) (J : Ino) (b : GoString) (hb : b ∈ defragTmpList)
    (q : Qp) (h : NamesH) :
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    snapPart L J (.only [b]) q h ⊢
      osNames (L := L) J (.only [b]) (.own q) h ∗
        (∀ o : Option (Nat × Nat × Ino), crOut J (.only [b]) b h (.own q) o ∗ crMeta o -∗
          snapPart L J (.only [b]) q (tmpAfter J b h o) ∗ crMeta o) := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  unfold snapPart
  iintro ⟨Hn, %n, #Hlb, %hs⟩
  iframe Hn
  iintro %o ⟨Hout, Hm⟩
  iframe Hm
  rcases o with _ | ⟨x, s, i⟩
  · simp only [crOut, tmpAfter]
    iframe Hout
    iexists n; iframe Hlb; ipureintro; exact hs
  simp only [crOut, tmpAfter]
  icases Hout with ⟨-, -, Hn⟩
  iframe Hn
  iexists n; iframe Hlb
  ipureintro
  apply defragTmp_log hb hs
  intro j
  rw [GMap.lookup_insert]
  simp


/-- Atomic update for the real exclusive-create spec. On an abort,
the loop gets the original ticket back. A completed attempt changes
the ticket and the member's half to the very same history. -/
theorem defragTmp_au [go.BasicIntoValInj] [GoLocalContext] [go.Semantics] [os.Assumptions]
    (L : GooseLocalGS GF) (J : Ino) (γ : GName) (N : Namespace) (hN : ↑N ⊆ osAuMask)
    (b : GoString) (h : NamesH) :
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    inv N (tmpRow L J γ) ∗ ghostVar γ (1 : Qp).half (some (b, h)) ⊢
      osAUnc (osNames (L := L) J (.only [b]) (.own (1 : Qp).half) h)
        (fun o => iprop(crOut J (.only [b]) b h (.own (1 : Qp).half) o ∗ crMeta o))
        (fun o => iprop(ghostVar γ (1 : Qp).half (some (b, tmpAfter J b h o)) ∗ crMeta o)) := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  iintro ⟨#Hi, Hg⟩
  iapply osAUnc_coiter (L := L) _ _ _ (ghostVar γ (1 : Qp).half (some (b, h))) $$ [] Hg
  iintro !> Hg
  unfold osAUncPre
  iintro Hnc
  imod inv_acc hN $$ Hi with ⟨Hrow, Hclose⟩
  imod Hrow with Hrow
  iunfold tmpRow at Hrow
  icases Hrow with ⟨%st, Hg', Ht⟩
  ihave %he := ghostVar_agree γ _ _ _ _ $$ Hg Hg'
  subst st
  isimp only [tmpContents] at Ht
  icases Ht with ⟨%hb, Hpart, Hr⟩
  icases defragTmp_create L J b hb _ h $$ Hpart with ⟨Hn, Hback⟩
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ osAuMask \ ↑N from Iris.Std.LawfulSet.empty_subset)) with Hmc
  imodintro
  iframe Hn Hnc
  isplit
  · iintro Hn
    imod Hmc with -
    icases Hback $$ %none [Hn] with ⟨Hp, -⟩
    · isimp only [crOut, crMeta]; iframe Hn
    imod Hclose $$ [Hg' Hp Hr] with -
    · inext; iunfold tmpRow; iexists some (b, h); iframe Hg'
      isimp only [tmpContents]; isimp only [tmpAfter] at Hp
      iframe Hp Hr; ipureintro; exact hb
    imodintro; iexact Hg
  iintro %o Ho
  imod Hmc with -
  icases Hback $$ %o Ho with ⟨Hp, Hm⟩
  imod ghostVar_update_halves (some (b, tmpAfter J b h o)) γ _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
  imod Hclose $$ [Hg' Hp Hr] with -
  · inext; iunfold tmpRow; iexists some (b, tmpAfter J b h o); iframe Hg'
    isimp only [tmpContents]; iframe Hp Hr; ipureintro; exact hb
  imodintro; isplitl [Hg]
  · iExactEq Hg; rfl
  iExactEq Hm; rfl

omit Of in
/-- Publish the temporary names once. The idle ticket goes to the cell. -/
theorem defragTmp_alloc (L : GooseLocalGS GF) (J : Ino) (h : NamesH) (N : Namespace) (E : CoPset) :
    snapPart L J (.only defragTmpList) 1 h ⊢
      |={E}=> ∃ γ : GName, inv N (tmpRow L J γ) ∗
        ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)) := by
  iintro Ht
  imod ghostVar_alloc (none : Option (GoString × NamesH)) with ⟨%γ, Hg⟩
  icases (ghostVar_split_half γ 1 _).1 $$ Hg with ⟨Hg, Hg'⟩
  imod inv_alloc N E (tmpRow L J γ) $$ [Ht Hg'] with #Hi
  · inext; iunfold tmpRow; iexists none; iframe Hg'
    isimp only [tmpContents]; iexists h; iexact Ht
  imodintro; iexists γ; iframe Hi Hg

/-- Select the generated name before calling OpenFile. This is outside
the OS update, so the shared filesystem invariant is available. -/
theorem defragTmp_begin [go.BasicIntoValInj] (L : GooseLocalGS GF) (R : Roots) (J : Ino)
    (γ : GName) (N : Namespace) (b : GoString) (hb : b ∈ defragTmpList)
    (E : CoPset) (hN : ↑N ⊆ E) (hE : ↑osShN ⊆ E \ ↑N) :
    osSharedInv (L := L) R ∗ inv N (tmpRow L J γ) ∗
      ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)) ⊢
      |={E}=> ∃ h : NamesH, osNames (L := L) J (.only [b]) (.own (1 : Qp).half) h ∗
        ghostVar γ (1 : Qp).half (some (b, h)) := by
  iintro ⟨#Hsi, #Hi, Hg⟩
  imod inv_acc hN $$ Hi with ⟨Hrow, Hclose⟩
  imod Hrow with Hrow
  iunfold tmpRow at Hrow
  icases Hrow with ⟨%st, Hg', Ht⟩
  ihave %he := ghostVar_agree γ _ _ _ _ $$ Hg Hg'
  subst st
  isimp only [tmpContents] at Ht
  icases Ht with ⟨%h, Hp⟩
  let k := h.restrict J ((NameSet.only defragTmpList).inter [b])
  imod defragTmp_take L R J h b hb _ hE $$ [$Hsi $Hp] with ⟨Hcode, Hp, Hr⟩
  imod ghostVar_update_halves (some (b, k)) γ _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
  imod Hclose $$ [Hg' Hp Hr] with -
  · inext; iunfold tmpRow; iexists some (b, k); iframe Hg'
    isimp only [tmpContents]
    isplitr; · ipureintro; exact hb
    isplitl [Hp]; · iExactEq Hp; rfl
    iexists _; iexact Hr
  imodintro
  iexists k; iframe Hg; iExactEq Hcode; rfl

/-- Rejoin on a collision, after removal or after the successful rename.
Even a leftover regular file is safe. The next attempt uses O_EXCL. -/
theorem defragTmp_end [go.BasicIntoValInj] (L : GooseLocalGS GF) (R : Roots) (J : Ino)
    (γ : GName) (N : Namespace) (b : GoString) (h : NamesH)
    (E : CoPset) (hN : ↑N ⊆ E) (hE : ↑osShN ⊆ E \ ↑N) :
    osSharedInv (L := L) R ∗ inv N (tmpRow L J γ) ∗
      osNames (L := L) J (.only [b]) (.own (1 : Qp).half) h ∗
      ghostVar γ (1 : Qp).half (some (b, h)) ⊢
      |={E}=> ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)) := by
  iintro ⟨#Hsi, #Hi, Hcode, Hg⟩
  imod inv_acc hN $$ Hi with ⟨Hrow, Hclose⟩
  imod Hrow with Hrow
  iunfold tmpRow at Hrow
  icases Hrow with ⟨%st, Hg', Ht⟩
  ihave %he := ghostVar_agree γ _ _ _ _ $$ Hg Hg'
  subst st
  isimp only [tmpContents] at Ht
  icases Ht with ⟨%hb, Hp, %k, Hr⟩
  iunfold snapPart at Hp
  icases Hp with ⟨Hn, Hfacts⟩
  have hf := (osNames_frac (L := L) J (.only [b]) (1 : Qp).half (1 : Qp).half h).2
  rw [Qp.half_add_half] at hf
  ihave Hfull := hf $$ [$Hn $Hcode]
  imod snapPart_merge L R J _ _ (.only defragTmpList) h k _ hE
    (os.nameSet_merge_single _ b hb) $$ [$Hsi $Hr Hfull Hfacts] with ⟨%l, Ht, -⟩
  · iunfold snapPart; iframe Hfull Hfacts
  imod ghostVar_update_halves (none : Option (GoString × NamesH)) γ _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
  imod Hclose $$ [Hg' Ht] with -
  · inext; iunfold tmpRow; iexists none; iframe Hg'
    isimp only [tmpContents]; iexists l; iexact Ht
  imodintro; iexact Hg

end claim

section attempt
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [sem : go.Semantics] [os.Assumptions]

open Iris.ProgramLogic Iris.Std

/-- One attempt in CreateTemp's loop. Keep the chosen claim split on
success for the copy and rename. On error the idle ticket is reusable
immediately, including for another attempt at the same name. -/
theorem wp_defragTmp_attempt (hOpen : os.OpenFile.specCreateExclSnc (GF := GF) (hG := hG))
    (R : Roots) (dir b : GoString) (J : Ino) (dq : DFrac) (qc : Qp)
    (γ : GName) (N : Namespace) (hN : ↑N ⊆ osAuMask) (hb : b ∈ defragTmpList)
    (flag : w64) (perm : w32) (hx : OpenExclOk (flag ||| W64 0x80000).toNat)
    (hpm : perm &&& W32 0o600 = W32 0o600) (hok : NameOk b) :
    let L := hG.goose_localGS
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗
        osPathS R dir dq J ∗ osCallPerm (callKey R dir) qc ∗ inv N (tmpRow L J γ) ∗
        ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)) }}
      (App (App (App (Val (@! os.OpenFile)) (Val #(child dir b))) (Val #flag)) (Val #perm))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R dir dq J ∗
        osCallPerm (callKey R dir) qc ∗
        ((∃ (fd : w64) (x s : Nat) (i : Ino) (h' : NamesH), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧
              h'.cur !! b = some (.file i) ∧ PathFits (child dir b)⌝ ∗
            osNames J (.only [b]) (.own (1 : Qp).half) h' ∗ ghostVar γ (1 : Qp).half (some (b, h')) ∗
            osLogged x (crEnt J b i s) ∗ osMeta i (.own 1) newMeta ∗
            os.ownFile f fd (child dir b) (.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)) ∗
          ⌜err ≠ interface.nil ∧ f = null⌝ ∗ ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e) }} := by
  intro L
  have hE : (↑osShN : CoPset) ⊆ ⊤ \ ↑N := by
    intro x hx
    exact LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun he => (LawfulSet.mem_diff.1 (hN x he)).2 hx⟩
  iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hc, #Hi, Hg⟩ HΦ
  iapply fupd_wp
  imod defragTmp_begin L R J γ N b hb ⊤ CoPset.subseteq_top hE $$ [$Hsi $Hi $Hg] with ⟨%h, Hn, Hg⟩
  ihave Hau := defragTmp_au L J γ N hN b h $$ [$Hi $Hg]
  imodintro
  iapply wp_fupd
  wp_apply hOpen dir b flag perm R J dq h (1 : Qp).half (1 : Qp).half qc
      (fun o => iprop(ghostVar γ (1 : Qp).half (some (b, tmpAfter J b h o)) ∗ crMeta o))
      hx hok (Qp.half_add_half 1) hpm
    $$ [$Hpkg $Hos $Hsi $Hp $Hc $Hn $Hau] as %f %err ⟨Hp, Hc, %o, ⟨Hg, Hm⟩, Ho, -, Hres⟩
  icases Hres with (⟨%fd, %x, %s, %i, %he, Hf, Hoff, Hfd⟩ | Herr)
  · obtain ⟨he, hfd, rfl, hf⟩ := he
    isimp only [crOut] at Ho
    isimp only [crMeta] at Hm
    icases Ho with ⟨-, Hl, Hn⟩
    imodintro
    iapply HΦ
    iframe Hp Hc
    ileft
    iexists fd, x, s, i, tmpAfter J b h (some (x, s, i))
    iframe Hg Hl Hm Hf Hoff Hfd
    isimp only [tmpAfter]; iframe Hn
    ipureintro; exact ⟨he, hfd, by simp [NamesH.log], hf⟩
  ihave Hn : osNames J (.only [b]) (.own (1 : Qp).half) (tmpAfter J b h o) $$ [Ho]
  · rcases o with _ | ⟨x, s, i⟩
    · iExactEq Ho; rfl
    · isimp only [crOut] at Ho
      icases Ho with ⟨-, -, Hn⟩; iExactEq Hn; rfl
  imod defragTmp_end L R J γ N b _ ⊤ CoPset.subseteq_top hE $$ [$Hsi $Hi $Hn $Hg] with Hg
  imodintro
  iapply HΦ
  iframe Hp Hc
  iright; iframe Hg Herr

end attempt
end Perennial.EtcdGrove.etcd_dist.Skel
