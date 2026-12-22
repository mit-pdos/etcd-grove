/- A bound a member keeps across crashes, for any state of its store (Lean-first, #102 item 9).

Every start of a member serves from fresh ghost names, while clients hold facts at one stable name per
member. `M H` is the member's authority at the committed raft log `H` (what clients were told is at most
`H`'s), `C l H` says that the generation whose store has the ghost name `l` has reached `H`. The body's
invariant: until the crash, the authority is at a log `H` that the serving generation, if one is up, has
reached. The authority comes back out only by the crash (`token n.stop`), and a generation serves only once
it has reached the log the authority was at (`start`). `AuthMemberFloor` and `LeaseMemberFloor` are earlier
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

/-- See the file header: the authority at `H`, not yet serving (`H` the log it started from) or served by the
generation of name `l`, which has reached `H`; nothing once crashed. -/
def body (H₀ : List EntryModel) (n : MemberFloorNames) : IProp GF :=
  iprop((∃ H, M H ∗ ((⌜H = H₀⌝ ∗ dghostVar n.phase (.own 1) (none : Option GName)) ∨
      ∃ l : GName, dghostVar n.phase .discard (some l) ∗ token n.start ∗ C l H)) ∨
    crashed ∗ token n.stop)

variable [hMt : ∀ H, Timeless (M H)] [hCt : ∀ l H, Timeless (C l H)] [hCp : ∀ l H, Persistent (C l H)]

instance body_timeless (H₀ : List EntryModel) (n : MemberFloorNames) : Timeless (body M C H₀ n) := by
  unfold body; infer_instance

/-- The right to begin serving, from the authority's log `H`. -/
def start (H : List EntryModel) : IProp GF := iprop(∃ n, inv N (body M C H n) ∗ token n.start)

/-- The right to take the authority back after the crash. -/
def crash : IProp GF := iprop(∃ n H, inv N (body M C H n) ∗ token n.stop)

/-- The generation whose store has the name `l` serves. -/
def live (l : GName) : IProp GF :=
  iprop(∃ n H, inv N (body M C H n) ∗ dghostVar n.phase .discard (some l))

omit hMt hCt hCp in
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

theorem serve (H₀ : List EntryModel) (l : GName) :
    start N M C H₀ ∗ notCrashed ∗ C l H₀ ⊢ |={⊤}=> notCrashed ∗ live N M C l := by
  unfold start
  iintro ⟨⟨%n, #Hi, Hs⟩, Hnc, #HL⟩
  iinv Hi with >H Hcl
  iunfold body at H
  icases H with (⟨%H, Hf, (⟨%heq, Hph⟩ | ⟨%l', -, Hs', -⟩)⟩ | ⟨#Hcr, -⟩)
  · subst H
    imod dghostVar_update (some l) n.phase none $$ Hph with Hph
    imod dghostVar_persist n.phase 1 (some l) $$ Hph with #Hph
    imod Hcl $$ [Hf Hs] with -
    · inext; iunfold body; ileft; iexists H₀; iframe Hf
      iright; iexists l; iframe Hph Hs
      iexact HL
    imodintro; iframe Hnc
    iunfold live; iexists n, H₀; iframe Hi Hph
  · iexfalso; iapply token_exclusive $$ Hs Hs'
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- The serving generation opens the authority, at a log it has reached, and leaves it at one it has reached. -/
theorem access (l : GName) (E : CoPset) (hE : ↑N ⊆ E) (P : IProp GF) :
    live N M C l ∗ notCrashed ∗ (∀ H, M H ∗ C l H ==∗ ∃ A, M A ∗ C l A ∗ P) ⊢ |={E}=> notCrashed ∗ P := by
  unfold live
  iintro ⟨⟨%n, %H₀, #Hi, #Hph⟩, Hnc, Hk⟩
  iinv Hi with >H Hcl
  iunfold body at H
  icases H with (⟨%H, Hf, (⟨-, Hph'⟩ | ⟨%l', #Hph', Hs, #HL⟩)⟩ | ⟨#Hcr, -⟩)
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hph Hph'
    contradiction
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hph Hph'
    have he : l = l' := Option.some.inj h
    ispecialize Hk $$ %H
    imod Hk $$ [Hf] with ⟨%A, Hf, #HA, HP⟩
    · iframe Hf; rw [he]; iexact HL
    imod Hcl $$ [Hf Hs] with -
    · inext; iunfold body; ileft; iexists A; iframe Hf
      iright; iexists l; iframe Hph Hs HA
    imodintro; iframe Hnc HP
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

end Perennial.EtcdGrove.etcd_dist.floor
