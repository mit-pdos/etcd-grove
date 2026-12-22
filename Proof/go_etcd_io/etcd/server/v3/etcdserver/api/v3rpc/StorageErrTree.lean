/- Only the two context sentinels are compared before the error map.
   Neither is an errno sentinel. A match can only be the root error. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.StorageErrMapKey
public import Proof.errors.NewVar
public import Proof.errors.ErrTree

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.v3rpc
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

abbrev storageDE : GoInterface :=
  interface.mkOk _root_.Perennial.context.deadlineExceededError.ty #(zero_val _root_.Perennial.context.deadlineExceededError)

def storageTyped (i : GoInterfaceOk) : Prop :=
  _root_.Perennial.errors.IsPointerError i ∨ ∃ e : w64, i = ⟨syscall.Errno.ty, #e⟩

section pure
variable [GoLocalContext] [GoSemanticsFunctions]
theorem storageTyped.key (i : GoInterfaceOk) (h : storageTyped i) : storageKey (.ok i) := by
  rcases h with hp | ⟨e, rfl⟩
  · exact Or.inl (errKeyOk_ptr i hp)
  · exact Or.inr ⟨e, rfl⟩

theorem storageTyped.de (i : GoInterfaceOk) (h : storageTyped i) : deTypedErr i := by
  rcases h with hp | ⟨e, rfl⟩
  · obtain ⟨t, _, ht, _⟩ := hp
    exact fun h => absurd (h.symm.trans ht) (de_ne_ptr t)
  · exact fun h => absurd h errno_ne_de

theorem storageTyped.ne_de (i : GoInterfaceOk) (h : storageTyped i) : interface.ok i ≠ storageDE := by
  intro he
  cases he
  rcases h with ⟨t, _, ht, _⟩ | ⟨e, he⟩
  · exact de_ne_ptr t ht
  · exact errno_ne_de (congrArg GoInterfaceOk.ty he.symm)

theorem storageTyped.treeTyped (S : GoInterface → Prop) (hs : ∀ i, S (interface.ok i) → storageTyped i) (x : Loc) :
    _root_.Perennial.errors.TreeTyped S (esErr x) := by
  intro i j hi hj h
  cases hj
  rcases hs i hi with ⟨_, l, _, hv⟩ | ⟨_, rfl⟩
  · exact ⟨l, hv⟩
  · exact absurd h (errno_ne_ptr _)

structure StorageTarget (t : GoInterface) (xp xe xn xu : Loc) : Prop where
  typed : ErrnoIsTarget t
  perm : t ≠ esErr xp
  exist : t ≠ esErr xe
  missing : t ≠ esErr xn
  unsupp : t ≠ esErr xu
  ne : ∀ e : w64, t ≠ interface.mkOk syscall.Errno.ty #e

theorem storageTarget_de (xp xe xn xu : Loc) : StorageTarget storageDE xp xe xn xu := by
  have h : ∀ x, storageDE ≠ esErr x := by
    intro x he
    exact de_ne_ptr _ ((interface_mkOk_inj _ _ _ _).1 he).1
  refine ⟨?_, h _, h _, h _, h _, ?_⟩
  · apply errnoIsTarget_not_es
    intro tii ht
    cases ht
    exact de_ne_ptr _
  · intro e he
    exact errno_ne_de ((interface_mkOk_inj _ _ _ _).1 he).1.symm

end pure

theorem storageTarget_cancel [_root_.Perennial.errors.Assumptions] (x xp xe xn xu : Loc) :
    errnoIsVars (GF := GF) xp xe xn xu ⊢
      x.[_root_.Perennial.errors.errorString, go!"s"] ↦□ go!"context canceled" -∗
      ⌜StorageTarget (esErr x) xp xe xn xu⌝ := by
  iintro #Hv #Hc
  iunfold errnoIsVars at Hv
  icases Hv with ⟨-, -, -, -, #Hp, #He, #Hn, #Hu⟩
  ihave %hp := _root_.Perennial.errors.errorString_ne x xp _ _ (by decide) $$ Hc Hp
  ihave %he := _root_.Perennial.errors.errorString_ne x xe _ _ (by decide) $$ Hc He
  ihave %hn := _root_.Perennial.errors.errorString_ne x xn _ _ (by decide) $$ Hc Hn
  ihave %hu := _root_.Perennial.errors.errorString_ne x xu _ _ (by decide) $$ Hc Hu
  ipureintro
  have h : ∀ y, x ≠ y → esErr x ≠ esErr y := by
    intro y hne hEq
    exact hne (go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 hEq).2)
  refine ⟨errnoIsTarget_pointer _ ⟨_, x, rfl, rfl⟩, h xp hp, h xe he, h xn hn, h xu hu, ?_⟩
  intro e hEq
  exact errno_ne_ptr _ ((interface_mkOk_inj _ _ _ _).1 hEq).1.symm

private abbrev atomNode (t : GoInterface) (i : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ S : GoInterface → Prop, _root_.Perennial.errors.errorIsNode S (fun _ => False) t i)

private theorem storageString_node [ErrorStringLeaf] (t : GoInterface) (x : Loc) :
    ⊢ atomNode (GF := GF) t ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩ := by
  obtain ⟨_, ⟨-, hU1, hU2⟩, hIs⟩ := errorString_leaf x
  iintro !> %S
  unfold _root_.Perennial.errors.errorIsNode _root_.Perennial.errors.errorWalkNode
  simp only [hIs, hU1, hU2, ↓reduceIte]
  isplitr
  · ipureintro; intro h; cases h
  · ipureintro; intro _ h; cases h

private theorem storageErrno_node [syscall.Assumptions] (t : GoInterface) (xp xe xn xu : Loc)
    (ht : StorageTarget t xp xe xn xu) (e : w64) :
    errnoIsVars (GF := GF) xp xe xn xu ⊢ atomNode t ⟨syscall.Errno.ty, #e⟩ := by
  obtain ⟨hIs, hU⟩ := errno_methods (GF := GF) (hG := hG)
  iintro #Hv !> %S
  unfold _root_.Perennial.errors.errorIsNode _root_.Perennial.errors.errorWalkNode
  simp only [hIs, hU, reduceCtorEq, ↓reduceIte]
  isplitr
  · iintro !> %Φ - HΦ
    wp_apply (Errno.Is.wp_proof e t xp xe xn xu ht.typed) $$ [Hv] as %b %hb
    · iexact Hv
    iapply HΦ; ipureintro
    exact fun h => Bool.noConfusion (h.symm.trans (hb.2 ht.perm ht.exist ht.missing ht.unsupp))
  · ipureintro; intro _ h; cases h

def storageTest (err t : GoInterface) : IProp GF :=
  iprop(∃ S : GoInterface → Prop,
    _root_.Perennial.errors.errorIsTree S (fun _ => False) t ∗
    ⌜S err ∧ (∀ i, S (interface.ok i) → storageTyped i) ∧ (S t → err = t)⌝)

private theorem atom_test (t : GoInterface) (i : GoInterfaceOk) (hi : storageTyped i) :
    atomNode (GF := GF) t i ⊢ storageTest (interface.ok i) t := by
  iintro #Ha
  iunfold storageTest
  iexists (· = interface.ok i)
  isplitl
  · iintro !> %j %hj
    cases hj
    iapply Ha
  ipureintro
  exact ⟨rfl, fun _ h => by cases h; exact hi, Eq.symm⟩

private theorem path_test [os.Assumptions] (t : GoInterface) (pe : Loc) (i : GoInterfaceOk)
    (hi : storageTyped i) (ht : t ≠ interface.ok i) :
    atomNode (GF := GF) t i ∗ structFieldRef io.fs.PathError go!"Err" pe ↦□ interface.ok i ⊢
      storageTest (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe) t := by
  obtain ⟨hPIs, hPU⟩ := pathError_methods (GF := GF) (hG := hG)
  let p := interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe
  let S : GoInterface → Prop := fun e => e = p ∨ e = interface.ok i
  iintro ⟨#Ha, #He⟩
  iunfold storageTest
  iexists S
  isplitl
  · iintro !> %j %hj
    rcases hj with hj | hj
    · unfold p at hj; cases hj
      unfold _root_.Perennial.errors.errorIsNode _root_.Perennial.errors.errorWalkNode
      simp only [hPIs, hPU, reduceCtorEq, ↓reduceIte]
      isplitr
      · ipureintro; intro h; cases h
      iintro !> %Φ - HΦ
      wp_apply wp_pathError_Unwrap pe (interface.ok i) $$ [He]
      · iexact He
      iapply HΦ; ipureintro
      refine ⟨Or.inr rfl, ?_⟩
      intro e he
      rw [List.mem_singleton.mp he]
      exact Or.inr rfl
    · unfold p at hj; cases hj
      iapply Ha
  ipureintro
  refine ⟨Or.inl rfl, ?_, fun h => (h.resolve_right ht).symm⟩
  intro j hj
  rcases hj with hj | hj
  · unfold p at hj; cases hj; exact Or.inl ⟨_, pe, rfl, rfl⟩
  · cases hj; exact hi

theorem storageBaseCause_test [os.Assumptions] [syscall.Assumptions] [ErrorStringLeaf]
    (err t : GoInterface) (xp xe xn xu : Loc) (ht : StorageTarget t xp xe xn xu) :
    storageBaseCause (GF := GF) err ∗ errnoIsVars xp xe xn xu ⊢ storageTest err t := by
  iintro ⟨#H, #Hv⟩
  iunfold storageBaseCause at H
  icases H with (%hs | ⟨%e, %he, He⟩ | HX)
  · obtain ⟨x, rfl⟩ := hs
    iapply atom_test t _ (Or.inl (errorString_leaf x).1)
    iapply storageString_node
  · have hen : errnoErr e = interface.mkOk syscall.Errno.ty #e := by
      unfold errnoErr; simp only [he, ↓reduceIte]
    have hi : storageTyped ⟨syscall.Errno.ty, #e⟩ := Or.inr ⟨e, rfl⟩
    ihave #Han := storageErrno_node t xp xe xn xu ht e $$ Hv
    icases He with (%heq | Hp)
    · rw [heq, hen]
      iapply atom_test t _ hi $$ Han
    · iunfold os.errnoPathErr at Hp
      icases Hp with ⟨%pe, %op, %path, %herr, -, -, #HE⟩
      isimp only [hen] at HE
      rw [herr]
      iapply path_test t pe _ hi (ht.ne e) $$ [Han HE]
      iframe Han HE
  · iunfold storageExistPath at HX
    icases HX with ⟨%pe, %x, %herr, #HE, #HG⟩
    iunfold errnoIsVars at Hv
    icases Hv with ⟨-, #Hv, -⟩
    icombine HG Hv gives %hx
    have hne : t ≠ esErr x := by rw [hx]; exact ht.exist
    rw [herr]
    iapply path_test t pe _ (Or.inl (errorString_leaf x).1) hne $$ [HE]
    iframe HE
    iapply storageString_node

theorem storageCause_test [os.Assumptions] [syscall.Assumptions] [ErrorStringLeaf]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    (err t : GoInterface) (xp xe xn xu : Loc) (ht : StorageTarget t xp xe xn xu)
    (xc : Loc) (htc : t = esErr xc ∨ t = storageDE) :
    storageCause (GF := GF) err ∗ errnoIsVars xp xe xn xu ∗
      xc.[_root_.Perennial.errors.errorString, go!"s"] ↦□ go!"context canceled" ⊢ storageTest err t := by
  iintro ⟨#H, #Hv, #Hc⟩
  iunfold storageCause at H
  icases H with (Hb | ⟨%ei, %c, %he, Hw, Hch⟩)
  · iapply storageBaseCause_test err t xp xe xn xu ht $$ [Hb Hv]
    iframe Hb Hv
  iunfold storageChild at Hch
  icases Hch with ⟨#Hb, #Hne⟩
  ihave %hne := Hne $$ %xc Hc
  ihave Ht := storageBaseCause_test c t xp xe xn xu ht $$ [Hb Hv]
  · iframe #
  iunfold storageTest at Ht
  icases Ht with ⟨%S, #Htree, %hs⟩
  iunfold fmt.wrapsTo at Hw
  icases Hw with ⟨%l, %heq, #Hl⟩
  subst err ei
  iunfold storageTest
  let w := interface.mkOk (go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) #l
  iexists (fun e => S e ∨ e = w)
  isplitr
  · ihave Hnew := wrap_errorIsTree S (fun _ => False) t l c hs.1 $$ [Hl Htree]
    · iframe Hl Htree
    isimp only [false_and] at Hnew
    iexact Hnew
  ipureintro
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · intro i hi
    rcases hi with hi | hi
    · exact hs.2.1 i hi
    · unfold w at hi; cases hi; exact Or.inl ⟨_, l, rfl, rfl⟩
  · rintro (h | h)
    · rcases htc with hc | hd
      · exact absurd ((hs.2.2 h).trans hc) hne
      · rw [hd] at h
        exact absurd rfl (storageTyped.ne_de _ (hs.2.1 _ h))
    · exact h.symm

end Perennial.EtcdGrove.v3rpc
end
