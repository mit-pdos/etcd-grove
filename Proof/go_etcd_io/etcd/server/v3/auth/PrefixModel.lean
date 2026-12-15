/-
Model of the fresh-prefix interface for the simple token provider.  The model's
private cells witness uniqueness.  Its clients only obtain linear ghost-map
fragments and cannot deduce anything about specific physical addresses.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Base
public import Proof.go_etcd_io.etcd.server.v3.auth.Tokens

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace auth.prefix

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

def letters : GoString := go!"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"

/-- The finite set of possible simple-token prefixes. -/
def words : Nat → List GoString
  | 0 => [[]]
  | n + 1 => letters.flatMap fun x => (words n).map (x :: ·)

theorem words_ok (s : GoString) (n : Nat) (h : s ∈ words n) :
    s.length = n ∧ tokPrefixOk s := by
  induction n generalizing s with
  | zero =>
    simp only [words, List.mem_singleton] at h
    subst s; simp [tokPrefixOk]
  | succ n ih =>
    obtain ⟨x, hx, hx'⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx'
    have hne : W8 32 ≠ x := by
      intro he
      subst x
      exact (by decide : W8 32 ∉ letters) hx
    obtain ⟨hlen, hok⟩ := ih t ht
    exact ⟨by simp [hlen], fun hm => (List.mem_cons.mp hm).elim hne hok⟩

/-- Index the finite alphabet in base 52, using even slots so that an odd address reaches the error arm. -/
def slot (s : GoString) : Loc :=
  ⟨2 * (s.foldl (fun n x => n * 52 + letters.idxOf x) (0 : Nat) : Nat) + 2⟩

section model
variable [GooseExts] [GoGlobalContext]

/-- The model consults a finite table. A missing entry reports an error. -/
def pick : List GoString → val
  | [] => LamV BAnon (Pair (Val #(go!""))
      (App (Val (GoInstruction (GoLoad go.error)))
        (App (Val (GoInstruction (GlobalVarAddr ErrAuthFailed))) (Val #()))))
  | s :: rest => LamV "x"
      (If (App (Val (GoInstruction (GoOp GoEquals (go.GoType.PointerType go.uint64))))
           (Pair (Var "x") (Val #(slot s))))
        (Val (PairV #s #(GoInterface.nil)))
        (App (Val (pick rest)) (Var "x")))

/-- Model body with the calling convention of `(*tokenSimple).genTokenPrefix`. -/
def model (xs : List GoString) : val :=
  LamV BAnon (Lam BAnon (App (Val (pick xs)) (Alloc (Val #()))))

end model

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem pick_spec (xs : List GoString) (l : Loc) (e : GoInterfaceOk) :
    {{ (globalAddr ErrAuthFailed ↦□ GoInterface.ok e : IProp GF) }}
      (App (Val (pick xs)) (Val #l))
    {{ (s : GoString) (err : GoInterface), RET (PairV #s #err);
      ⌜(s ∈ xs ∧ slot s = l ∧ err = .nil) ∨ (s = [] ∧ err = .ok e)⌝ }} := by
  induction xs with
  | nil =>
    rw [pick]
    wp_start as #He
    wp_auto
    iapply HΦ
    ipureintro; exact Or.inr ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [pick]
    wp_start as #He
    wp_if_destruct
    · iapply HΦ
      ipureintro; left; simp_all
    · wp_apply ih $$ [$He] as %s %err %h
      iapply HΦ
      ipureintro
      exact h.imp_left fun ⟨ht, heq⟩ => ⟨List.mem_cons_of_mem _ ht, heq⟩

/-- One exclusive right to install the prefix at index zero. -/
def fresh (γ : GName) (s : GoString) : IProp GF :=
  ghostMapElem γ s (DFrac.own 1) ()

/-- The trusted method's interface. Its hidden state can be initialized with
an empty issued set. Each successful call adds its prefix to that set and
delivers exclusive ownership of the corresponding entry. -/
def spec (body : val) : Prop :=
  ∃ state : GName → IProp GF,
    (∀ E : CoPset, ⊢ |={E}=> ∃ γ, □ state γ) ∧
    ∀ (p : Loc) (γ : GName) (e : GoInterfaceOk),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
           globalAddr ErrAuthFailed ↦□ GoInterface.ok e ∗ □ state γ }}
        (App (App (Val body) (Val #p)) (Val #()))
      {{ (s : GoString) (err : GoInterface), RET (PairV #s #err);
        (⌜s ∈ words 16 ∧ err = .nil⌝ ∗ fresh γ s) ∨
        ⌜s = [] ∧ err = .ok e⌝ }}

def stateBody (γ : GName) : IProp GF :=
  iprop(∃ issued : GMap GoString Unit, ghostMapAuth γ 1 issued ∗
    [∗map] s ↦ _u ∈ issued, heapPointsto (slot s) (.own 1) #())

def state (γ : GName) : IProp GF :=
  inv (nroot .@ "prefix_generator") (stateBody γ)

theorem state_alloc (E : CoPset) :
    ⊢ |={E}=> ∃ γ, □ state (GF := GF) γ := by
  imod (ghost_map_alloc_empty (GF := GF) (K := GoString) (V := Unit)) with ⟨%γ, Ha⟩
  imod inv_alloc (nroot .@ "prefix_generator") E (stateBody γ) $$ [Ha] with #Hi
  · inext; iunfold stateBody; iexists ∅; iframe Ha
    iapply (BigSepM.bigSepM_empty).2; itrivial
  imodintro; iexists γ; iintro !>; iunfold state; iexact Hi

theorem state_issue (γ : GName) (s : GoString) :
    state (GF := GF) γ ∗ heapPointsto (slot s) (.own 1) #() ⊢ |={⊤}=> fresh γ s := by
  unfold state stateBody
  iintro ⟨#Hi, Hs⟩
  iinv Hi with ⟨%issued, >Ha, >Hm⟩ Hcl
  cases hk : issued.lookup s with
  | some u =>
    icases (BigSepM.bigSepM_lookup_acc
      (Φ := fun k (_ : Unit) => heapPointsto (GF := GF) (slot k) (.own 1) #()) hk).1 $$ Hm
      with ⟨H0, -⟩
    icombine Hs H0 gives %Hv
    exact absurd (DFrac.valid_op_own Hv.1) (by simp)
  | none =>
    imod ghost_map_insert s () hk $$ Ha with ⟨Ha, Hf⟩
    imod Hcl $$ [Ha Hm Hs] with -
    · inext; iexists issued.insert s (); iframe Ha
      iapply (BigSepM.bigSepM_insert hk).2; iframe Hs Hm
    imodintro; iunfold fresh; iexact Hf

theorem model_spec (xs : List GoString) (hxs : ∀ s ∈ xs, s ∈ words 16) :
    spec (GF := GF) (hG := hG) (model xs) := by
  refine ⟨state, state_alloc, ?_⟩
  intro p γ e
  unfold model
  wp_start as ⟨#He, #Hi⟩
  iapply wp_fupd
  wp_apply wp_alloc_untyped _ (isPanic_intoVal _) as %l Hl
  wp_apply pick_spec xs l e $$ [$He] as %s %err %h
  rcases h with ⟨hs,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · imod state_issue γ s $$ [$Hi $Hl] with Hf
    imodintro; iapply HΦ; ileft; iframe Hf; ipureintro; exact ⟨hxs s hs, rfl⟩
  · imodintro; iapply HΦ; iright; ipureintro; exact ⟨rfl, rfl⟩

theorem implOk_witness : spec (GF := GF) (hG := hG) (model (words 16)) :=
  model_spec _ (fun _ h => h)

/-- A client can retain the set of prefixes it has received. The resulting
record survives token expiry, including administrative disable and re-enable. -/
def issued (γ : GName) (S : GoString → Prop) : IProp GF :=
  iprop(□ ∀ t : GoString, ⌜S t⌝ -∗ ghostMapElem γ t DFrac.discard ())

theorem issued_empty (γ : GName) : ⊢ issued (GF := GF) γ (fun _ => False) := by
  iunfold issued; iintro !> %t %h; exact h.elim

theorem fresh_insert (γ : GName) (S : GoString → Prop) (s : GoString) :
    issued (GF := GF) γ S ∗ fresh γ s ⊢
      |==> (⌜¬ S s⌝ ∗ issued γ (fun t => t = s ∨ S t)) := by
  unfold issued fresh
  iintro ⟨#Hset, Hfresh⟩
  by_cases hs : S s
  · ihave #Hold := Hset $$ %s %hs
    ihave %hne := ghostMapElem_frac_ne γ s s DFrac.discard (DFrac.own 1) () ()
      discard_own_one_invalid $$ Hold Hfresh
    exact (hne rfl).elim
  imod (ghostMapElem_persist s γ (DFrac.own 1) ()) $$ Hfresh with #Hins
  imodintro; isplitr
  · ipureintro; exact hs
  iintro !> %t %h
  rcases h with rfl | ht
  · iexact Hins
  · iapply Hset $$ %t %ht

/-- Exhaustion rules out any further success. This is partial correctness,
as with other Goose triples. It does not assume termination under OOM. -/
theorem exhausted (body : val) (h : spec (GF := GF) (hG := hG) body) :
    ∃ state : GName → IProp GF,
      (∀ E : CoPset, ⊢ |={E}=> ∃ γ, □ state γ) ∧
      ∀ (p : Loc) (γ : GName) (e : GoInterfaceOk),
        {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
             globalAddr ErrAuthFailed ↦□ GoInterface.ok e ∗ □ state γ ∗
             issued γ (fun s => s ∈ words 16) }}
          (App (App (Val body) (Val #p)) (Val #()))
        {{ RET (PairV #(go!"") #(GoInterface.ok e)); True }} := by
  obtain ⟨state, halloc, hcall⟩ := h
  refine ⟨state, halloc, ?_⟩
  intro p γ e
  iintro %Φ ⟨#Hpkg, #He, #Hi, Hset⟩ HΦ
  iapply wp_fupd
  iapply hcall p γ e
  · iframe Hpkg He Hi
  inext; iintro %s %err H
  icases H with (⟨%hs, Hfresh⟩ | %herr)
  · imod fresh_insert γ (fun t => t ∈ words 16) s $$ [$Hset $Hfresh] with ⟨%hne, -⟩
    exact (hne hs.1).elim
  · obtain ⟨rfl, rfl⟩ := herr
    imodintro; iapply HΦ; itrivial

/-- The only step using the method table. Its entry must unfold to exactly the
body covered by the spec. -/
theorem method_spec (body : val)
    [MethodUnfold (go.GoType.PointerType tokenSimple.ty) go!"genTokenPrefix" body]
    (h : spec (GF := GF) (hG := hG) body) :
    ∃ state : GName → IProp GF,
      (∀ E : CoPset, ⊢ |={E}=> ∃ γ, □ state γ) ∧
      ∀ (p : Loc) (γ : GName) (e : GoInterfaceOk),
        {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
             globalAddr ErrAuthFailed ↦□ GoInterface.ok e ∗ □ state γ }}
          (App (Val (p @!! go.GoType.PointerType tokenSimple.ty @!! go!"genTokenPrefix")) (Val #()))
        {{ (s : GoString) (err : GoInterface), RET (PairV #s #err);
          (⌜s ∈ words 16 ∧ err = .nil⌝ ∗ fresh γ s) ∨ ⌜s = [] ∧ err = .ok e⌝ }} := by
  obtain ⟨state, halloc, hcall⟩ := h
  refine ⟨state, halloc, ?_⟩
  intro p γ e
  iintro %Φ ⟨#Hpkg, #He, #Hi⟩ HΦ
  wp_method_call; wp_call
  iapply hcall p γ e
  · iframe Hpkg He Hi
  · inext; iexact HΦ

end proof
end auth.prefix
end EtcdGrove
end Perennial
