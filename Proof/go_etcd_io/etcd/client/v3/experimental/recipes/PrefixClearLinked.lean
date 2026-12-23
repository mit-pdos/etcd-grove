/- A linearizable prefix read and the revision of the put responsible for each record. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.InvRecipesClient
public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceHistory
public import Proof.go_etcd_io.etcd.client.v3.KMGet
public import Proof.go_etcd_io.etcd.cache.v3.Cache__get

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode client mvcc txn
open go_etcd_io.etcd.cache.v3 (statusErrOk)

/-- Every put under pfx targets k, at or before h. Revision zero is the
initial entry of the full log. Deletes and writes elsewhere are unrestricted. -/
def prefixPuts (pfx : GoString) (h : w64) (k : GoString) (L : Log) : Prop :=
  ∀ i cs, L[i]? = some cs → ∀ k' v l, Change.put k' v l ∈ cs →
    pfx <+: k' → k' = k ∧ i ≤ sint.nat h

theorem prefixPuts_mono {pfx k : GoString} {h : w64} {L L' : Log}
    (hL : L <+: L') (hp : prefixPuts pfx h k L') : prefixPuts pfx h k L := by
  obtain ⟨xs, rfl⟩ := hL
  intro i cs he
  apply hp i cs
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).choose]
  exact he

private theorem mod_source (r : w64) :
    ∀ (cs : List Change) (s : List EtcdKv) (v : EtcdKv), v ∈ applyChanges r s cs →
      v ∈ s ∨ (v.modRev = r ∧ ∃ val l, Change.put v.key val l ∈ cs)
  | [], _, _, hv => .inl hv
  | c :: cs, s, v, hv => by
    rw [applyChanges_cons] at hv
    rcases mod_source r cs _ v hv with hu | ⟨he, val, l, hp⟩
    · cases c with
      | del _ => exact .inl (mem_applyChange_del hu).1
      | put k val l =>
        rcases mem_putKv hu with hu | ⟨hk, hr, -⟩
        · exact .inl hu
        exact .inr ⟨hr, val, l, by rw [hk]; exact List.mem_cons_self⟩
    exact .inr ⟨he, val, l, List.mem_cons_of_mem _ hp⟩

/-- Every surviving record was written by a real put at its mod revision. -/
theorem mod_put (L : Log) (hlen : L.length < 2 ^ 63) (j : Nat) (hj : j < L.length)
    (v : EtcdKv) (hv : v ∈ stateAt L j) :
    ∃ cs val l, L[uint.nat v.modRev]? = some cs ∧ Change.put v.key val l ∈ cs := by
  induction j with
  | zero =>
    rw [stateAt_zero L hj] at hv
    rcases mod_source _ _ _ _ hv with hs | ⟨he, val, l, hput⟩
    · simp at hs
    exact ⟨_, val, l, by rw [he]; exact List.getElem?_eq_getElem hj, hput⟩
  | succ j ih =>
    rw [stateAt_succ L j hj] at hv
    rcases mod_source _ _ _ _ hv with hs | ⟨he, val, l, hput⟩
    · exact ih (by omega) hs
    exact ⟨_, val, l, by rw [he, hl_nat_W64 _ (by omega)]; exact List.getElem?_eq_getElem hj, hput⟩

theorem prefixPuts_mod (pfx : GoString) (h : w64) (k : GoString) (L : Log)
    (j : Nat) (hlen : L.length < 2^63) (hj : j < L.length) (hh : 0 ≤ sint.Z h)
    (hp : prefixPuts pfx h k L) (v : EtcdKv) (hv : v ∈ stateAt L j)
    (hk : pfx <+: v.key) : v.key = k ∧ sint.Z v.modRev ≤ sint.Z h := by
  obtain ⟨cs, val, l, he, hput⟩ := mod_put L hlen j hj v hv
  obtain ⟨hk', hle⟩ := hp _ cs he v.key val l hput hk
  exact ⟨hk', by word⟩

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

section
variable [EM : EtcdModel GF]

def prefixRead (pfx : GoString) (r : w64) (resp : Loc) : IProp GF :=
  iprop(∃ (R : w64) (s : List EtcdKv) (sl : GoSlice) (m : KvMap),
    getRespRev resp R ∗ etcdReached R ∗ □ etcdState R pfx s ∗
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗
    sl ↦*□ (m.map Prod.snd) ∗ kvValsAt m s ∗
    ⌜sint.Z r ≤ sint.Z R ∧ sint.Z sl.len = s.length⌝)

theorem read_prefix_of_get (pfx : GoString) (r : w64) (resp : Loc) :
    kvGetResultC (GF := GF) pfx r (opGetModel pfx [withPrefixM]) resp GoInterface.nil ⊢
      prefixRead pfx r resp := by
  unfold kvGetResultC
  iintro (%Hne | ⟨-, %R, #Hrev, #HR, -, -, %Hle, Hkvs⟩)
  · exact False.elim (Hne rfl)
  rw [ite_eq_left (opGetModel_withPrefix_isPrefixGet pfx)]
  icases Hkvs with ⟨%m, #Hm, #Hresp⟩
  ihave ⟨%s, #Hs, %Hlen, #Hvals⟩ := isEtcdKvs_elim R pfx m $$ Hm
  iunfold getRespKvs at Hresp
  icases Hresp with ⟨%sl, #Hsl, #Hps⟩
  ihave %Hn := ownSlice_len $$ Hps
  unfold prefixRead
  iexists R, s, sl, m
  iframe Hrev HR Hs Hsl Hps Hvals
  ipureintro
  rw [List.length_map, Hlen.1] at Hn
  exact ⟨Hle.1 (opGetModel_withPrefix_serializable pfx), by word⟩

end
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- Linearizable Get(ctx, key, WithPrefix()) with revision floor r.
An error carries no observation of the prefix. -/
theorem wp_Get_prefix [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (api : Loc) (γ : KMNames) (key : GoString) (hp : key ≠ [])
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (sl : GoSlice) (r : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      isKv api γ.kv false ∗ kmInv γ ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      optsAt sl [withPrefixM] ∗ etcdReached (EM := etcdModelOfKV γ) r ∗
      ⌜key.length ≤ recipesPfxMax⌝ }}
    (App (App (App (Val #(methods (kvIfaceOf api).ty go!"Get" (kvIfaceOf api).v))
      (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ statusErrOk err ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗
        prefixRead (EM := etcdModelOfKV γ) key r resp)) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hinv, #Hctx, #He, #Ho, #Hr, %Hlen⟩ HΦ
  have hnp : ¬ opGetPanics [withPrefixM] := by
    rintro ⟨-, h⟩; simp [op_simps] at h
  have hx : (opGetModel key [withPrefixM]).getExact := by
    simp [OpFull.getExact, op_simps, hp]
  have hs : (opGetModel key [withPrefixM]).base.sortSet = false := by simp [op_simps, hp]
  ihave #Hsi : sortNamesIf (GF := GF) (opGetModel key [withPrefixM]).base.sortSet $$ []
  · rw [hs]; unfold sortNamesIf; simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  ihave #Hopts := optsAt_res sl [withPrefixM] iprop(True) $$ Ho
  iapply kv_get_km api γ false key hp ci cd key sl [withPrefixM] iprop(True) r
    hnp (opGetModel_withPrefix_t key) hx (opGetModel_withPrefix_serializable key)
    (cacheGet_size (by word)) $$ [Hlt] [HΦ]
  · iframe Hlt
    iframe #
  inext
  iintro %resp %err ⟨Hlt, -, #Hres, -, #Hse⟩
  iapply HΦ
  iframe Hlt Hse
  by_cases h : err = GoInterface.nil
  · subst err
    iright
    isplitr
    · ipureintro; rfl
    iapply read_prefix_of_get (EM := etcdModelOfKV γ) key r resp $$ Hres
  ileft; ipureintro; exact h

end Perennial.EtcdGrove.recipes
