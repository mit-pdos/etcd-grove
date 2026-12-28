/-
What `v3discovery`'s functions read and build (`discovery.go`): the keys of a discovery cluster, and the list of
registrations of a `*clusterInfo`. Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.PkgInit
public import Proof.path.CleanIdem
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ClusterStr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A token or a registration's text the package's proofs take**: at most 2^27 bytes. etcd's server refuses a request of more than
`--max-request-bytes` (1.5 MiB by default), so a longer key or value is never stored; 2^27 is far above that, and
low enough that the sizes the client and `strings.Join` compute with do not overflow. A deployment's token and names and
addresses have at most 255 bytes (`typed.maxLen`). -/
def discTextOk (s : GoString) : Prop := s.length ≤ 2 ^ 27

/-! ## Keys -/

/-- `getClusterKeyPrefix(tok)`: `/_etcd/registry/<tok>`. -/
def clusterPfx (tok : GoString) : GoString := path.joinModel [go!"/_etcd/registry", tok]

/-- `getClusterSizeKey(tok)`: `/_etcd/registry/<tok>/_config/size`. -/
def sizeKey (tok : GoString) : GoString := path.joinModel [clusterPfx tok, go!"_config/size"]

/-- `getMemberKeyPrefix(tok)`: `/_etcd/registry/<tok>/members`. -/
def memberPfx (tok : GoString) : GoString := path.joinModel [clusterPfx tok, go!"members"]

/-- `getMemberKey(tok, id)`: `/_etcd/registry/<tok>/members/<id>`. -/
def memberKey (tok id : GoString) : GoString := path.joinModel [memberPfx tok, id]

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx hG sem in
theorem joinBuf_length_le (es : List GoString) : ∀ buf : GoString,
    (path.joinBuf es buf).length ≤ buf.length + (es.map List.length).sum + es.length := by
  induction es with
  | nil => intro buf; simp [path.joinBuf]
  | cons e es ih =>
    intro buf
    simp only [path.joinBuf, List.map_cons, List.sum_cons, List.length_cons]
    refine Nat.le_trans (ih _) ?_
    repeat' split
    all_goals first | omega | (simp only [List.length_append, List.length_cons, List.length_nil]; omega)

/-- `Join` of `es` is no longer than its elements and a separator each. -/
theorem joinModel_length_le (es : List GoString) :
    (path.joinModel es).length ≤ (es.map List.length).sum + es.length + 1 := by
  unfold path.joinModel
  split
  · simp
  · have h := joinBuf_length_le es []
    by_cases hb : path.joinBuf es [] = []
    · rw [hb]; have : (path.cleanModel []).length = 1 := by decide
      omega
    · have := path.cleanModel_length_le _ hb
      simp at h; omega

theorem clusterPfx_length (tok : GoString) : (clusterPfx tok).length ≤ tok.length + 32 := by
  have := joinModel_length_le [go!"/_etcd/registry", tok]
  have h : (go!"/_etcd/registry" : GoString).length = 15 := by decide
  unfold clusterPfx; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, h] at *; omega

theorem memberPfx_length (tok : GoString) : (memberPfx tok).length ≤ tok.length + 64 := by
  have := joinModel_length_le [clusterPfx tok, go!"members"]
  have h : (go!"members" : GoString).length = 7 := by decide
  have h2 := clusterPfx_length tok
  unfold memberPfx; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, h] at *; omega

theorem sizeKey_length (tok : GoString) : (sizeKey tok).length ≤ tok.length + 64 := by
  have := joinModel_length_le [clusterPfx tok, go!"_config/size"]
  have h : (go!"_config/size" : GoString).length = 12 := by decide
  have h2 := clusterPfx_length tok
  unfold sizeKey; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, h] at *; omega

theorem memberKey_length (tok id : GoString) : (memberKey tok id).length ≤ tok.length + id.length + 96 := by
  have := joinModel_length_le [memberPfx tok, id]
  have h2 := memberPfx_length tok
  unfold memberKey; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at *; omega

theorem clusterStr_append : ∀ es gs : List (GoString × GoString), es ≠ [] → gs ≠ [] →
    types.clusterStr es ++ go!"," ++ types.clusterStr gs = types.clusterStr (es ++ gs)
  | [], _, h, _ => absurd rfl h
  | [e], gs, _, hg => by
    obtain ⟨g, gs, rfl⟩ := List.exists_cons_of_ne_nil hg
    rw [List.singleton_append, types.clusterStr_cons, types.clusterStr_single, List.append_assoc]; rfl
  | e :: e' :: es, gs, _, hg => by
    have ih := clusterStr_append (e' :: es) gs (by simp) hg
    rw [List.cons_append, List.cons_append, types.clusterStr_cons, types.clusterStr_cons, ← List.cons_append, ← ih]
    simp only [List.append_assoc, List.cons_append]

/-- The text of clusters joined is the text of all their entries. -/
theorem clusterStr_flatten : ∀ ess : List (List (GoString × GoString)), (∀ es ∈ ess, es ≠ []) →
    (go!"," : GoString).intercalate (ess.map types.clusterStr) = types.clusterStr ess.flatten
  | [], _ => rfl
  | [es], _ => by simp
  | es :: fs :: ess, h => by
    have ih := clusterStr_flatten (fs :: ess) fun e he => h e (List.mem_cons_of_mem _ he)
    have hfs : (fs :: ess).flatten ≠ [] := by
      have := h fs (by simp)
      simp [this]
    rw [List.map_cons, List.map_cons, List.intercalate_cons_cons, ← List.map_cons, ih,
      show (es :: fs :: ess).flatten = es ++ (fs :: ess).flatten from rfl]
    exact clusterStr_append es _ (h es (by simp)) hfs

/-! ## A `*clusterInfo` -/

/-- **The `*clusterInfo` `l`** of the cluster `tok` holds the registrations `ms`, in order. -/
def ownCls (l : Loc) (tok : GoString) (ms : List memberInfo) : IProp GF :=
  iprop(∃ sl : GoSlice, structFieldRef clusterInfo go!"clusterToken" l ↦ tok ∗
    structFieldRef clusterInfo go!"members" l ↦ sl ∗ sl ↦* ms ∗ ownSliceCap memberInfo sl (DFrac.own 1))

/-- `Less`: the first created before the second. -/
def memLt (a b : memberInfo) : Bool := decide (sint.Z a.createRev' < sint.Z b.createRev')

theorem memLt_swo : slices.StrictWeakOrder (fun a b : memberInfo => memLt a b = true) where
  strict_weak_order_irrefl _ := by simp only [memLt, decide_eq_true_eq]; omega
  strict_weak_order_trans _ _ _ h1 h2 := by simp only [memLt, decide_eq_true_eq] at *; omega
  strict_weak_order_equiv :=
    ⟨fun _ => by simp only [memLt, decide_eq_true_eq]; omega, fun h => by simp only [memLt, decide_eq_true_eq] at *; omega,
      fun h1 h2 => by simp only [memLt, decide_eq_true_eq] at *; omega⟩

/-- The registrations are in creation order. -/
def ByRev (ms : List memberInfo) : Prop := ms.Pairwise fun a b => sint.Z a.createRev' ≤ sint.Z b.createRev'

/-- `add` takes the registration `m` on top of `ms`: a member's key, `name=url` in its value, no registration of the key. -/
def addable (tok : GoString) (ms : List memberInfo) (m : memberInfo) : Prop :=
  memberPfx tok <+: m.peerRegKey' ∧ 0 ≤ strings.indexRune m.peerURLsMap' (W32 61) ∧
    m.peerRegKey' ∉ ms.map (·.peerRegKey')

/-- An error whose `Error()` returns a string. -/
def errSays (err : GoInterface) : IProp GF :=
  iprop(∃ (e : GoInterfaceOk) (msg : GoString), ⌜err = GoInterface.ok e⌝ ∗
    □ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗ WP (App (Val #(methods e.ty go!"Error" e.v)) (Val #())) {{ Φ }})

instance errSays_persistent (err : GoInterface) : Persistent (errSays (GF := GF) err) := by
  unfold errSays; infer_instance

end defs

end v3discovery
end EtcdGrove
end Perennial
