/-
**The gRPC resolver over the endpoint manager** (`client/v3/naming/resolver`; #102 item 7, 2026-12-22): what it
reports to its `ClientConn`. The updates it has received up to a revision `c` (`epSince`): the endpoints at the state
`σ₀` where its watch channel opened, then the service's events after it. Each state it reports is the addresses left
by those updates (`epAddrs`), in some order, at revisions that never decrease (`connOk`, the contract of the
`ClientConn`'s `UpdateState`, over the caller's resource `R c`: `c` the revision last reported).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.EpDefs
public import Proof.go_etcd_io.etcd.client.v3.naming.resolver.Base
public import Proof.context.WatchCtx
public import Proof.fmt.SprintfPure
public import Perennial.Proof.sync
public import Perennial.Spec.strings.TrimPrefix

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.resolver.Assumptions]

/-! ## The updates, applied -/

/-- One update of the resolver's map, by key. -/
def upApply (m : GMap GoString EpUp) (u : EpUp) : GMap GoString EpUp :=
  if u.del then GMap.delete u.key m else <[u.key := u]> m

/-- **The registrations left by the updates `us`**, by key. -/
def upMap (us : List EpUp) : GMap GoString EpUp := us.foldl upApply ∅

theorem upMap_snoc (us : List EpUp) (u : EpUp) : upMap (us ++ [u]) = upApply (upMap us) u := by
  simp [upMap]

/-- **`addrs` are the addresses left by the updates `us`**, one per key, in some order. -/
def epAddrs (us : List EpUp) (addrs : List GoString) : Prop :=
  ∃ keys : List GoString, keys.Nodup ∧ (∀ k, k ∈ keys ↔ (upMap us !! k).isSome) ∧
    addrs = keys.map fun k => ((upMap us !! k).map EpUp.addr).getD []

/-- **The updates `ups` received up to the revision `c`** (persistent), by a channel opened at `σ₀`: the
endpoints at `σ₀`, then the service's events after it up to `c`. -/
def epSinceAt (γ : KVNames) (target : GoString) (σ₀ : KVState) (c : Nat) (ups : List EpUp) : IProp GF :=
  iprop(∃ σ : KVState, kvPast γ σ ∗ ⌜epPast target σ ∧ σ₀.rev ≤ c ∧ c ≤ σ.rev ∧
    ups = (epKvs target σ₀.kvs).map epUpKv ++ (epEvs target σ (σ₀.rev + 1) (c + 1)).map epUpOf⌝)

instance epSinceAt_persistent (γ : KVNames) (target : GoString) (σ₀ : KVState) (c : Nat) (ups : List EpUp) :
    Persistent (epSinceAt (GF := GF) γ target σ₀ c ups) := by
  unfold epSinceAt; infer_instance

/-- **The updates received up to `c`**, by a channel opened at some state of the past (persistent). -/
def epSince (γ : KVNames) (target : GoString) (c : Nat) (ups : List EpUp) : IProp GF :=
  iprop(∃ σ₀ : KVState, kvPast γ σ₀ ∗ ⌜kvLogOk σ₀ ∧ epPast target σ₀⌝ ∗ epSinceAt γ target σ₀ c ups)

instance epSince_persistent (γ : KVNames) (target : GoString) (c : Nat) (ups : List EpUp) :
    Persistent (epSince (GF := GF) γ target c ups) := by
  unfold epSince; infer_instance

/-- What the resolver has received after `n` values, the last at `c`. -/
def resGot (γ : KVNames) (target : GoString) (σ₀ : KVState) (n c : Nat) (ups : List EpUp) : IProp GF :=
  iprop(⌜n = 0 ∧ c = σ₀.rev ∧ ups = []⌝ ∨ ⌜n ≠ 0⌝ ∗ epSinceAt γ target σ₀ c ups)

instance resGot_persistent (γ : KVNames) (target : GoString) (σ₀ : KVState) (n c : Nat) (ups : List EpUp) :
    Persistent (resGot (GF := GF) γ target σ₀ n c ups) := by
  unfold resGot; infer_instance

/-- **The next value extends what was received.** -/
theorem resGot_step (γ : KVNames) (target : GoString) (σ₀ : KVState) (n c c' : Nat) (ups us : List EpUp)
    (h₀ : epPast target σ₀) :
    kvPast (GF := GF) γ σ₀ ∗ resGot γ target σ₀ n c ups ∗ epStep γ target σ₀ n c c' us ⊢
      ⌜c ≤ c'⌝ ∗ epSinceAt γ target σ₀ c' (ups ++ us) := by
  have hnil : ∀ (σ : KVState) (a : Nat), epEvs target σ a a = [] := by
    intro σ a; simp [epEvs]
  iintro ⟨#Hp0, #Hg, #Hs⟩
  iunfold epStep at Hs
  iunfold resGot at Hg
  icases Hs with (%h | ⟨%hz, %σ2, #Hp2, %h2⟩)
  · obtain ⟨hn, -, hus, hc⟩ := h
    subst hc
    icases Hg with (%hg | ⟨%hg, -⟩)
    · obtain ⟨-, hc, hu⟩ := hg
      isplitr
      · ipureintro; exact Nat.le_refl _
      iunfold epSinceAt
      iexists σ₀
      iframe Hp0
      ipureintro
      refine ⟨h₀, by omega, by omega, ?_⟩
      rw [hu, hus, hc, hnil]; simp
    · exact absurd hn hg
  obtain ⟨hpa, hc1, hc2, hus⟩ := h2
  isplitr
  · ipureintro; exact hc1
  icases Hg with (%hg | ⟨%hg, #Hg⟩)
  · obtain ⟨hn, hc, hu⟩ := hg
    iunfold epSinceAt
    iexists σ2
    iframe Hp2
    ipureintro
    refine ⟨hpa, by omega, hc2, ?_⟩
    rw [hu, hus, hz hn, hc]; simp
  · iunfold epSinceAt at Hg
    icases Hg with ⟨%σ1, #Hp1, %h1⟩
    obtain ⟨-, hr0, hr1, hups⟩ := h1
    ihave %ha := epEvs_past γ target σ1 σ2 $$ [$Hp1 $Hp2]
    iunfold epSinceAt
    iexists σ2
    iframe Hp2
    ipureintro
    refine ⟨hpa, by omega, hc2, ?_⟩
    rw [hups, hus, ha (σ₀.rev + 1) (c + 1) (by omega) (by omega) (by omega),
      epEvs_append target σ2 (a := σ₀.rev + 1) (b := c + 1) (c := c' + 1) (by omega) (by omega),
      List.map_append, List.append_assoc]

/-! ## The resolver's map -/

/-- The map's entry (a `*Update`, read-only) is the registration. -/
def upEntry (ol : Option Loc) (ou : Option EpUp) : IProp GF :=
  match ol, ou with
  | some l, some u => iprop(l ↦□ u.val)
  | none, none => iprop(True)
  | _, _ => iprop(False)

instance upEntry_persistent (ol : Option Loc) (ou : Option EpUp) : Persistent (upEntry (GF := GF) ol ou) := by
  unfold upEntry; split <;> infer_instance

/-- **The entries of the map `mm`** (`map[string]*Update`; persistent) are the registrations `m`. -/
def upEntries (mm : GMap GoString Loc) (m : GMap GoString EpUp) : IProp GF :=
  iprop(□ ∀ k : GoString, upEntry (mm !! k) (m !! k))

instance upEntries_persistent (mm : GMap GoString Loc) (m : GMap GoString EpUp) :
    Persistent (upEntries (GF := GF) mm m) := by
  unfold upEntries; infer_instance

theorem upEntries_empty : ⊢ upEntries (GF := GF) ∅ (upMap []) := by
  unfold upEntries upMap
  iintro !> %k
  simp only [List.foldl_nil, GMap.lookup_empty, upEntry]
  itrivial

theorem upEntries_isSome (mm : GMap GoString Loc) (m : GMap GoString EpUp) (k : GoString) :
    upEntries (GF := GF) mm m ⊢ ⌜(mm !! k).isSome = (m !! k).isSome⌝ := by
  unfold upEntries
  iintro #H
  ihave #Hk := H $$ %k
  cases h1 : mm !! k <;> cases h2 : m !! k <;> simp only [upEntry]
  · ipureintro; rfl
  · iexfalso; iexact Hk
  · iexfalso; iexact Hk
  · ipureintro; rfl

theorem upEntries_add (mm : GMap GoString Loc) (us : List EpUp) (u : EpUp) (l : Loc) (h : u.del = false) :
    upEntries (GF := GF) mm (upMap us) ∗ l ↦□ u.val ⊢ upEntries (<[u.key := l]> mm) (upMap (us ++ [u])) := by
  rw [upMap_snoc]
  unfold upEntries upApply
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#H, #Hl⟩ !> %k
  by_cases hk : u.key = k
  · subst hk
    rw [GMap.lookup_insert_eq, GMap.lookup_insert_eq]
    simp only [upEntry]
    iexact Hl
  · rw [GMap.lookup_insert_ne _ _ hk, GMap.lookup_insert_ne _ _ hk]
    iapply H

theorem upEntries_del (mm : GMap GoString Loc) (us : List EpUp) (u : EpUp) (h : u.del = true) :
    upEntries (GF := GF) mm (upMap us) ⊢ upEntries (GMap.delete u.key mm) (upMap (us ++ [u])) := by
  rw [upMap_snoc]
  unfold upEntries upApply
  simp only [h, ↓reduceIte]
  iintro #H !> %k
  by_cases hk : u.key = k
  · subst hk
    rw [GMap.lookup_delete_eq, GMap.lookup_delete_eq]
    simp only [upEntry]
    itrivial
  · rw [GMap.lookup_delete_ne _ hk, GMap.lookup_delete_ne _ hk]
    iapply H

/-! ## What it reports -/

/-- `resolver.Endpoint{Addresses: []resolver.Address{{Addr: a}}}`, its addresses at `asl`. -/
abbrev grpcEpVal (asl : GoSlice) : google_golang_org.grpc.resolver.Endpoint :=
  { Addresses' := asl, Attributes' := null }

/-- `resolver.Address{Addr: a}`. -/
abbrev grpcAddrVal (a : GoString) : google_golang_org.grpc.resolver.Address :=
  { Addr' := a, ServerName' := [], Attributes' := null, BalancerAttributes' := null, Metadata' := GoInterface.nil }

/-- **The `[]resolver.Endpoint` `sl`** (owned): one endpoint per address of `addrs`. -/
def grpcEpsAt (sl : GoSlice) (addrs : List GoString) : IProp GF :=
  iprop(∃ asls : List GoSlice, sl ↦* asls.map grpcEpVal ∗ [∗list] asl;a ∈ asls;addrs, asl ↦* [grpcAddrVal a])

/-- `resolver.State{Endpoints: sl}`. -/
abbrev grpcStateVal (sl : GoSlice) : google_golang_org.grpc.resolver.State :=
  { Addresses' := slice.nil, Endpoints' := sl, ServiceConfig' := null, Attributes' := null }

/-- **The contract of a `ClientConn`'s `UpdateState`** (persistent), over the caller's resource `R c`, `c` the
revision last reported: the resolver reports the addresses of the service at a revision no older, and ignores the
error returned. -/
def connOk (ci : GoInterfaceOk) (γ : KVNames) (target : GoString) (R : Nat → IProp GF) : IProp GF :=
  iprop(□ ∀ (sl : GoSlice) (addrs : List GoString) (c c' : Nat) (ups : List EpUp) (Φ : val → IProp GF),
    R c ∗ ⌜c ≤ c' ∧ epAddrs ups addrs⌝ ∗ grpcEpsAt sl addrs ∗ epSince γ target c' ups -∗
    ▷ (∀ e : GoInterface, R c' -∗ Φ #e) -∗
    WP (App (Val #(methods ci.ty go!"UpdateState" ci.v)) (Val #(grpcStateVal sl))) {{ Φ }})

instance connOk_persistent (ci : GoInterfaceOk) (γ : KVNames) (target : GoString) (R : Nat → IProp GF) :
    Persistent (connOk (GF := GF) ci γ target R) := by
  unfold connOk; infer_instance

/-- **The running resolver `r`** (owned, by whoever will `Close` it): `Close` gets the caller's resource back. -/
def isResolver (r : Loc) (R : Nat → IProp GF) : IProp GF :=
  iprop(∃ (cancel : GoFunc) (γc : _root_.Perennial.context.ContextNames),
    structFieldRef resolver.resolver go!"cancel" r ↦□ cancel ∗ context.cancelSpec cancel γc iprop(True) ∗
    sync.join.ownAdder (structFieldRef resolver.resolver go!"wg" r) (W32 1) iprop(∃ c : Nat, R c))

/-- The resolver as a `resolver.Resolver`. -/
abbrev resIface (r : Loc) : GoInterface := interface.mkOk (go.GoType.PointerType resolver.resolver.ty) #r

/-- The builder `builder{c: cl}` as a `resolver.Builder`. -/
abbrev builderIface (cl : Loc) : GoInterface := interface.mkOk resolver.builder.ty #({ c' := cl } : resolver.builder)

/-- **The service a target names**: its URL's path (or its opaque part), without the leading `/`. -/
def resTarget (t : google_golang_org.grpc.resolver.Target) : GoString :=
  _root_.Perennial.strings.trimPrefix (if t.URL'.Path' = [] then t.URL'.Opaque' else t.URL'.Path') go!"/"

/-- An error of a KV call is an argument `fmt` formats by its `Error()`. -/
theorem isArg_of_kvErr (e : GoInterfaceOk) :
    kvErr (GF := GF) (GoInterface.ok e) ⊢ _root_.Perennial.fmt.isArg (GoInterface.ok e) (.method fun _ => True) := by
  unfold kvErr
  iintro ⟨-, #H, -⟩
  ihave #Hs := go_etcd_io.etcd.cache.v3.errStrOk_of_statusErrOk (GoInterface.ok e) $$ H
  unfold go_etcd_io.etcd.cache.v3.errStrOk
  icases Hs $$ %e %rfl with ⟨#HE, %hF⟩
  iapply (fmt.isArg_error _ hF.1 hF.2)
  iunfold go_etcd_io.etcd.cache.v3.errorStringSpec at HE
  unfold _root_.Perennial.fmt.stringMethodSpec; iexact HE

end defs

end naming
end EtcdGrove
end Perennial
