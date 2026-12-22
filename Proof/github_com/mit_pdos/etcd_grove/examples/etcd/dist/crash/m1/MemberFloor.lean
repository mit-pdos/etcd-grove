/- A bound a member keeps across crashes, for any state of its store (Lean-first, #102 item 9).

Every start of a member serves from fresh ghost names, while clients hold facts at one stable name per
member. `M H` is the member's authority at the committed raft log `H` (what clients were told is at most
`H`'s), `C l H` says that the generation whose store has the ghost name `l` has reached `H`. The body's
invariant: until the crash, the authority is at the log `H₀` this start of the member found it at, or at one that
the generation which claimed it has reached. A generation claims the floor as soon as its store has a name
(`claim`), and may raise it from then on (`raise`: the health endpoints answer before the member is ready). Once
its store has reached `H₀` the floor is `live`: every log the authority is at is one the store has reached
(`access`). The authority comes back out only by the crash (`token n.stop`). `AuthMemberFloor` and `LeaseMemberFloor` are earlier
copies of this for the auth store and the lessor. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthMemberFloor

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.floor
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open authon (MemberFloorNames)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable (N : Namespace) (M : List EntryModel → IProp GF) (C : GName → List EntryModel → IProp GF)

/-- See the file header: the authority at `H`, unclaimed, or claimed by the generation of name `l`; nothing once
crashed. -/
def body (H₀ : List EntryModel) (n : MemberFloorNames) : IProp GF :=
  iprop((∃ H, M H ∗ ((⌜H = H₀⌝ ∗ dghostVar n.phase (.own 1) (none : Option GName)) ∨
      ∃ l : GName, dghostVar n.phase .discard (some l) ∗ token n.start ∗ (⌜H = H₀⌝ ∨ C l H))) ∨
    crashed ∗ token n.stop)

variable [hMt : ∀ H, Timeless (M H)] [hCt : ∀ l H, Timeless (C l H)] [hCp : ∀ l H, Persistent (C l H)]

instance body_timeless (H₀ : List EntryModel) (n : MemberFloorNames) : Timeless (body M C H₀ n) := by
  unfold body; infer_instance

/-- The right to claim the floor, from the authority's log `H`. -/
def start (H : List EntryModel) : IProp GF := iprop(∃ n, inv N (body M C H n) ∗ token n.start)

/-- The right to take the authority back after the crash. -/
def crash : IProp GF := iprop(∃ n H, inv N (body M C H n) ∗ token n.stop)

/-- The generation whose store has the name `l` has claimed the floor, whose authority it found at `H₀`. -/
def claimed (H₀ : List EntryModel) (l : GName) : IProp GF :=
  iprop(∃ n, inv N (body M C H₀ n) ∗ dghostVar n.phase .discard (some l))

omit hMt hCt hCp in
instance claimed_persistent (H₀ : List EntryModel) (l : GName) : Persistent (claimed N M C H₀ l) := by
  unfold claimed; infer_instance

/-- The generation whose store has the name `l` has claimed the floor and reached the log it found it at. -/
def live (l : GName) : IProp GF := iprop(∃ H₀, claimed N M C H₀ l ∗ C l H₀)

omit hMt hCt in
instance live_persistent (l : GName) : Persistent (live N M C l) := by unfold live; infer_instance

theorem alloc (H : List EntryModel) : M H ⊢ |={⊤}=> start N M C H ∗ crash N M C := by
  iintro Hf
  imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%φ, Hph⟩
  imod token_alloc (GF := GF) with ⟨%s, Hs⟩
  imod token_alloc (GF := GF) with ⟨%t, Ht⟩
  let n : MemberFloorNames := ⟨φ, s, t⟩
  imod inv_alloc N ⊤ (body M C H n) $$ [Hf Hph] with #Hinv
  · inext; iunfold body; ileft; iexists H
    isplitl [Hf]
    · iexact Hf
    ileft
    isplitr
    · ipureintro; rfl
    iexact Hph
  imodintro
  isplitl [Hs]
  · iunfold start; iexists n; iframe Hinv; iexact Hs
  · iunfold crash; iexists n, H; iframe Hinv; iexact Ht

theorem recover : crash N M C ∗ crashed ⊢ |={⊤}=> ∃ H, M H := by
  unfold crash
  iintro ⟨⟨%n, %H₀, #Hi, Ht⟩, #Hc⟩
  iinv Hi with >H Hcl
  iunfold body at H
  icases H with (⟨%H, Hf, -⟩ | ⟨-, Ht'⟩)
  · imod Hcl $$ [Ht] with -
    · inext; iunfold body; iright; iframe Hc Ht
    imodintro; iexists H; iexact Hf
  · iexfalso; iapply token_exclusive $$ Ht Ht'

theorem claim (H₀ : List EntryModel) (l : GName) :
    start N M C H₀ ∗ notCrashed ⊢ |={⊤}=> notCrashed ∗ claimed N M C H₀ l := by
  unfold start
  iintro ⟨⟨%n, #Hi, Hs⟩, Hnc⟩
  iinv Hi with >H Hcl
  iunfold body at H
  icases H with (⟨%H, Hf, (⟨%heq, Hph⟩ | ⟨%l', -, Hs', -⟩)⟩ | ⟨#Hcr, -⟩)
  · imod dghostVar_update (some l) n.phase none $$ Hph with Hph
    imod dghostVar_persist n.phase 1 (some l) $$ Hph with #Hph
    imod Hcl $$ [Hf Hs] with -
    · inext; iunfold body; ileft; iexists H; iframe Hf
      iright; iexists l; iframe Hph Hs
      ileft; ipureintro; exact heq
    imodintro; iframe Hnc
    iunfold claimed; iexists n; iframe Hi Hph
  · iexfalso; iapply token_exclusive $$ Hs Hs'
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- The claiming generation opens the authority, and leaves it where it was or at a log it has reached. -/
theorem raise (H₀ : List EntryModel) (l : GName) (E : CoPset) (hE : ↑N ⊆ E) (P : IProp GF) :
    claimed N M C H₀ l ∗ notCrashed ∗ (∀ H, M H ==∗ ∃ A, M A ∗ (⌜A = H⌝ ∨ C l A) ∗ P) ⊢
      |={E}=> notCrashed ∗ P := by
  unfold claimed
  iintro ⟨⟨%n, #Hi, #Hph⟩, Hnc, Hk⟩
  iinv Hi with >H Hcl
  iunfold body at H
  icases H with (⟨%H, Hf, (⟨-, Hph'⟩ | ⟨%l', #Hph', Hs, #HL⟩)⟩ | ⟨#Hcr, -⟩)
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hph Hph'
    contradiction
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hph Hph'
    have he : l = l' := Option.some.inj h
    subst he
    ispecialize Hk $$ %H
    imod Hk $$ Hf with ⟨%A, Hf, #HA, HP⟩
    imod Hcl $$ [Hf Hs] with -
    · inext; iunfold body; ileft; iexists A; iframe Hf
      iright; iexists l; iframe Hph Hs
      icases HA with (%hA | HA)
      · subst hA; iexact HL
      · iright; iexact HA
    imodintro; iframe Hnc HP
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

theorem serve (H₀ : List EntryModel) (l : GName) : claimed N M C H₀ l ∗ C l H₀ ⊢ live N M C l := by
  unfold live
  iintro ⟨#H, #HC⟩
  iexists H₀; iframe H HC

/-- The serving generation opens the authority, at a log it has reached, and leaves it at one it has reached. -/
theorem access (l : GName) (E : CoPset) (hE : ↑N ⊆ E) (P : IProp GF) :
    live N M C l ∗ notCrashed ∗ (∀ H, M H ∗ C l H ==∗ ∃ A, M A ∗ C l A ∗ P) ⊢ |={E}=> notCrashed ∗ P := by
  unfold live claimed
  iintro ⟨⟨%H₀, ⟨%n, #Hi, #Hph⟩, #H0⟩, Hnc, Hk⟩
  iinv Hi with >H Hcl
  iunfold body at H
  icases H with (⟨%H, Hf, (⟨-, Hph'⟩ | ⟨%l', #Hph', Hs, #HL⟩)⟩ | ⟨#Hcr, -⟩)
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hph Hph'
    contradiction
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hph Hph'
    have he : l = l' := Option.some.inj h
    subst he
    ihave #HC : C l H $$ []
    · icases HL with (%hH | HL)
      · subst hH; iexact H0
      · iexact HL
    ispecialize Hk $$ %H
    imod Hk $$ [Hf] with ⟨%A, Hf, #HA, HP⟩
    · iframe Hf HC
    imod Hcl $$ [Hf Hs] with -
    · inext; iunfold body; ileft; iexists A; iframe Hf
      iright; iexists l; iframe Hph Hs
      iright; iexact HA
    imodintro; iframe Hnc HP
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

end Perennial.EtcdGrove.etcd_dist.floor
