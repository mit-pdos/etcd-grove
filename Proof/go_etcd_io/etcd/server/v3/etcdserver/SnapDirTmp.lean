/- Crash recovery of the snapshot directory with the defrag names split off. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapNames
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirCrashInput
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmp

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.snapCrash
open Iris Iris.BI Iris.ProofMode Fs backend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [GoLocalContext] [go.Semantics] {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]

/-- A crash reader is tied to the directory by its path, even when
the member registered it before learning the directory inode. -/
def tmpAccess (L : GooseLocalGS GF) (sd : GoString) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  onFs iprop(∀ (Q : OsState → OsState → Prop) (L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V : Hist) (R : Roots) (J : Ino), osPathS (L := L) R sd DFrac.discard J -∗
      tmpRead Q L L' D tt V R J (⊤ \ ↑snapDirN))

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx [GoLocalContext] [go.Semantics] in
/-- The file system's shared invariant is outside the snapshot directory's: its steps can be taken with the
latter open. -/
theorem osShN_snapDirN : (↑osShN : CoPset) ⊆ ⊤ \ ↑snapDirN := by
  unfold osShN snapDirN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot (by decide : "osfsShared" ≠ "rafthttp_snap_dir") p ⟨hp, h'⟩⟩

end Perennial.EtcdGrove.snapCrash

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Fs backend

/-- This invariant can be opened both during exclusive create and
inside the snapshot directory's crash proof. -/
abbrev defragTmpN : Namespace := snapTmpN

theorem defragTmpN_au : (↑defragTmpN : CoPset) ⊆ osAuMask := by
  unfold osAuMask defragTmpN snapTmpN osN osShN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  exact ⟨⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide : "defrag_tmp" ≠ "osfs") p ⟨hp, h⟩⟩,
    fun h => ndot_ne_disjoint nroot (by decide : "defrag_tmp" ≠ "osfsShared") p ⟨hp, h⟩⟩

theorem defragTmpN_snap : (↑defragTmpN : CoPset) ⊆ ⊤ \ ↑snapDirN := by
  unfold defragTmpN snapTmpN snapDirN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide : "defrag_tmp" ≠ "rafthttp_snap_dir") p ⟨hp, h⟩⟩

theorem defragTmpN_shared : (↑osShN : CoPset) ⊆ (⊤ \ ↑snapDirN) \ ↑defragTmpN := by
  unfold osShN snapDirN defragTmpN snapTmpN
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
  by_cases he : a = b
  · subst a; exact hs b (List.mem_singleton_self _)
  · exact hk a ((NameSet.mem_diff _ _ _).mpr ⟨ha, by simpa using he⟩)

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

end claim
end Perennial.EtcdGrove.etcd_dist.Skel
