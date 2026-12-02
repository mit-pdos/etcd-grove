/- Lean-first (no Rocq counterpart).

# `etcd/dist`: `BootFacts` of every well-formed deployment (`bootFacts_of_wf`)

`BootFacts d boot` (`TopLevelDefs.lean`: `BootCore (distPs d) (distCtxs d) boot`) holds of every well-formed
deployment `d`, at the log `bootOf (bootGo.members (distURLs d) d.token)`: one entry per peer, in `distPs`' order,
of term 1 and type 1 (`EntryConfChange`), its data `proto.Marshal`'s bytes of the peer's boot conf change
(`ccBootWire id ctx`, the context `json.Marshal` of the member). The k8s crash statement's internal obligation
`ObBootFacts` (`notes/k8s-crash-scope.md`, "KC-7"); until now only the one-member witness had it
(`BootFactsSat.lean`, `pgBootCore`).

- `bootCore_of_members`: `BootCore` of the peers and contexts of any member list `M` at `bootOf M`, from facts
  of `M` alone (every member plain and a voter, its context short, at most 1000 members, the peer URLs pairwise
  disjoint, the ids' 16 low bits distinct and nonzero). The context of a member decodes back to it
  (`bootGo.ccMemberOf_memberJSON`, the encoding/json model's round trip), so the boot members are `M`.
- `bootFacts_of_wf`: those facts of a well-formed deployment's members (`memberD d mm`, `BootGoD.mem_members`):
  names `nameOk`, peer addresses `addrOk` (so plain, ASCII, at most 21 bytes), ids distinct (so the members'
  one peer URLs are: an id is a function of the URL and the token).

Pure; a defs module. No axiom and no `sorry`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.BootGoD
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.TopLevelWitness

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **The bootstrap log of the members `M`**: per member, in order, the conf change adding it, at term 1,
type 1 (`EntryConfChange`), its bytes `proto.Marshal`'s (`ccBootWire`) of `ConfChange{AddNode, id, ctx}`
with the context `json.Marshal` of the member. -/
def bootOf (M : List apply.MemberM) : List LogEntry :=
  M.map fun m => ⟨W64 1, W32 1, ccBootWire m.id (bootGo.memberJSON m)⟩

/-- The data of a list of Go entries is the data of the log entries it was made from. -/
theorem toEntries_map_data (l : List LogEntry) (base : Nat) :
    (LogEntry.toEntries l base).map (·.Data') = l.map (·.data) := by
  apply List.ext_getElem?
  intro k
  unfold LogEntry.toEntries
  rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  rfl

/-- The boot members of a log are those its entries' data decode to. -/
theorem bootMembers_toEntries (l : List LogEntry) (base : Nat) :
    bootMembers (LogEntry.toEntries l base) =
      (l.map (·.data)).filterMap fun d => (ccDecodeV1 d).map fun m => membership.ccMemberOf m.context := by
  rw [← toEntries_map_data l base, List.filterMap_map]
  rfl

/-- The `varint` of a member's id and of a short context's length: `ccBootWire` is at most 23 bytes
longer than the context. -/
theorem ccBootWire_length (id : w64) (ctx : List w8) (h : ctx.length < 2 ^ 64) :
    (ccBootWire id ctx).length ≤ ctx.length + 24 := by
  have hv1 := varintEnc_length_w64 (uint.nat id) (by simp [uint.nat]; exact id.isLt)
  have hv2 := varintEnc_length_w64 ctx.length h
  rw [ccBootWire_bytes]
  by_cases hc : ctx = []
  · simp only [hc, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [hc, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    omega

/-- **`BootCore` of a member list** (see the file header). -/
theorem bootCore_of_members (M : List apply.MemberM)
    (hplain : ∀ m ∈ M, membership.memberPlain m)
    (hvoter : ∀ m ∈ M, m.isLearner = false)
    (hlen : ∀ m ∈ M, (bootGo.memberJSON m).length ≤ 1000)
    (hcount : M.length ≤ 1000)
    (hascii : ∀ m ∈ M, ∀ u ∈ m.peerURLs, asciiStr u)
    (hdisj : M.Pairwise fun a b => ∀ u ∈ a.peerURLs, u ∉ b.peerURLs)
    (hlow : ((M.map (·.id)).map (fun id => uint.Z id % 2 ^ 16)).Nodup)
    (hnz : ∀ id ∈ M.map (·.id), uint.Z id % 2 ^ 16 ≠ 0) :
    BootCore (M.map (·.id)) (M.map bootGo.memberJSON) (bootOf M) := by
  have hdec : ∀ m ∈ M, ccDecodeV1 (ccBootWire m.id (bootGo.memberJSON m)) =
      some ⟨W32 0, m.id, bootGo.memberJSON m, W64 0⟩ :=
    fun m hm => ccDecodeV1_bootWire _ _ (by have := hlen m hm; omega)
  have hmem : ∀ e ∈ bootOf M, ∃ m ∈ M, e = ⟨W64 1, W32 1, ccBootWire m.id (bootGo.memberJSON m)⟩ := by
    intro e he
    simp only [bootOf, List.mem_map] at he
    obtain ⟨m, hm, rfl⟩ := he
    exact ⟨m, hm, rfl⟩
  refine ⟨?_, ?_, ?_, hlow, hnz, ?_, ?_⟩
  · -- `BootLog`
    refine ⟨by simp [bootOf], by simp only [bootOf, List.length_map]; omega, ?_⟩
    intro k e hk
    simp only [bootOf, List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨m, hm, rfl⟩ := hk
    refine ⟨m.id, bootGo.memberJSON m, by simp [List.getElem?_map, hm], by simp [List.getElem?_map, hm],
      rfl, rfl, ?_⟩
    exact hdec m (List.mem_of_getElem? hm)
  · -- the conf changes: id `0`, an `AddNode` of a peer whose context is that member, a voter
    intro e he
    have hd := List.mem_map_of_mem (f := (·.Data')) he
    rw [toEntries_map_data, List.mem_map] at hd
    obtain ⟨e0, he0, hd⟩ := hd
    obtain ⟨m, hm, rfl⟩ := hmem e0 he0
    rw [← hd]
    refine ⟨ccIdOf_of_decode (hdec m hm), ?_⟩
    intro c hc
    rw [show (⟨W64 1, W32 1, ccBootWire m.id (bootGo.memberJSON m)⟩ : LogEntry).data =
      ccBootWire m.id (bootGo.memberJSON m) from rfl, hdec m hm] at hc
    cases hc
    refine ⟨rfl, (GMap.elem_of_list_to_set _ _).2 (List.mem_map_of_mem hm), ?_, ?_⟩
    · exact bootGo.ccContextOf_memberJSON m (hplain m hm)
    · show (membership.ccMemberOf (bootGo.memberJSON m)).isLearner = false
      rw [bootGo.ccMemberOf_memberJSON m (hplain m hm)]
      exact hvoter m hm
  · -- `bootURLsOk`: the boot members are `M`
    have hbm : bootMembers (LogEntry.toEntries (bootOf M) 0) = M := by
      rw [bootMembers_toEntries]
      simp only [bootOf, List.map_map]
      clear hmem hlow hnz hdisj hcount
      induction M with
      | nil => rfl
      | cons m M ih =>
        simp only [List.map_cons, List.filterMap_cons, Function.comp_apply]
        rw [hdec m (List.mem_cons_self ..)]
        simp only [Option.map_some]
        rw [bootGo.ccMemberOf_memberJSON m (hplain m (List.mem_cons_self ..))]
        rw [ih (fun x hx => hplain x (List.mem_cons_of_mem _ hx))
          (fun x hx => hvoter x (List.mem_cons_of_mem _ hx))
          (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
          (fun x hx => hascii x (List.mem_cons_of_mem _ hx))
          (fun x hx => hdec x (List.mem_cons_of_mem _ hx))]
    rw [bootURLsOk, hbm]
    exact ⟨fun m hm u hu => utf8Valid_of_ascii u (hascii m hm u hu), hdisj⟩
  · -- `bootDataOk`
    intro e he
    obtain ⟨m, hm, rfl⟩ := hmem e he
    show (ccBootWire m.id (bootGo.memberJSON m)).length + 64 ≤ bootCtxMax
    have h1 := hlen m hm
    have h2 := ccBootWire_length m.id (bootGo.memberJSON m) (by omega)
    unfold bootCtxMax
    omega
  · -- `bootWire`
    intro k e id ctx he hi hc
    simp only [bootOf, List.getElem?_map, Option.map_eq_some_iff] at he hi hc
    obtain ⟨m, hm, rfl⟩ := he
    obtain ⟨m', hm', rfl⟩ := hi
    obtain ⟨m'', hm'', rfl⟩ := hc
    rw [hm] at hm' hm''
    cases hm'
    cases hm''
    rfl

end pure

/-! ## A well-formed deployment's members -/

section wf
variable [GooseExts]

open BootGoD

/-- The bytes of `http://`. -/
theorem http_plainEnc : ∀ c ∈ (go!"http://" : GoString), JsonScan.plainEnc c := by decide

/-- A member's one peer URL, `http://peer` at an `addrOk` address, is plain. -/
theorem peerURL_plainEnc (p : GoString) (h : Net.addrOk p = true) :
    ∀ c ∈ (go!"http://" ++ p), JsonScan.plainEnc c := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact http_plainEnc c hc
  · rcases addrOk_bytes h c hc with h1 | h1 | h1
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · simp only [Net.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem memberD_plain {d : Deployment} (Hd : d.WellFormed) (mm : Member) (hmm : mm ∈ d.members) :
    membership.memberPlain (memberD d mm) := by
  refine ⟨nameOk_plainEnc _ (Hd.members.2.2.1 mm hmm), ?_, by simp [memberD]⟩
  intro u hu
  simp only [memberD, List.mem_singleton] at hu
  subst hu
  exact peerURL_plainEnc _ (Hd.peerAddrs.2 mm hmm).1

theorem memberD_json_length {d : Deployment} (Hd : d.WellFormed) (mm : Member) (hmm : mm ∈ d.members) :
    (bootGo.memberJSON (memberD d mm)).length ≤ 1000 := by
  have hp := memberD_plain Hd mm hmm
  have hq : ∀ s : List w8, (∀ c ∈ s, JsonScan.plainEnc c) →
      (models_lab.jsoncodec.jsonQuote s).length = s.length + 2 := by
    intro s hs; rw [models_lab.jsoncodec.jsonQuote_plain s hs]; simp
  have hd : (models_lab.jsoncodec.decU64 (memberD d mm).id).length ≤ 21 := by
    unfold models_lab.jsoncodec.decU64
    exact etcd_putget_dist.decNat_length_le 20 _ (by have := (memberD d mm).id.isLt; omega)
  have hu := hq (go!"http://" ++ mm.peer) (hp.2.1 _ (List.mem_singleton_self _))
  have hn := hq mm.name hp.1
  have h6 := addrOk_length_le (Hd.peerAddrs.2 mm hmm).1
  have h2 := Hd.members.2.2.2.2 mm hmm
  unfold typed.maxNameLen at h2
  have h3 : (go!"\"id\":" : GoString).length ≤ 10 := by decide
  have h4 : (go!",\"peerURLs\":" : GoString).length ≤ 20 := by decide
  have h5 : (go!",\"name\":" : GoString).length ≤ 10 := by decide
  have h7 : (go!"http://" : GoString).length = 7 := rfl
  unfold bootGo.memberJSON
  simp only [memberD, membership.jsonStrSlice, membership.jsonStrs, Bool.false_eq_true, ↓reduceIte,
    List.length_append, List.length_cons, List.length_nil] at hd hu hn ⊢
  by_cases hnm : mm.name = []
  · simp only [hnm, ↓reduceIte, List.length_nil] at hu ⊢; omega
  · simp only [hnm, ↓reduceIte, List.length_append, hn] at hu ⊢; omega

/-- **`BootFacts` of every well-formed deployment** (see the file header). -/
theorem bootFacts_of_wf {d : Deployment} (Hd : d.WellFormed) :
    BootFacts d (bootOf (bootGo.members (distURLs d) d.token)) := by
  have hU := distURLs_initOf d
  have hmem := fun x => mem_members Hd hU x
  have hperm := distPs_perm Hd
  have hps : distPs d = (bootGo.members (distURLs d) d.token).map (·.id) := rfl
  show BootCore (distPs d) (distCtxs d) _
  rw [show distCtxs d = (bootGo.members (distURLs d) d.token).map bootGo.memberJSON from rfl, hps]
  rw [hps] at hperm
  apply bootCore_of_members
  · intro m hm
    obtain ⟨mm, hmm, rfl⟩ := (hmem m).1 hm
    exact memberD_plain Hd mm hmm
  · intro m hm
    obtain ⟨mm, hmm, rfl⟩ := (hmem m).1 hm
    rfl
  · intro m hm
    obtain ⟨mm, hmm, rfl⟩ := (hmem m).1 hm
    exact memberD_json_length Hd mm hmm
  · have h1 := hperm.length_eq
    simp only [List.length_map, Deployment.ids] at h1
    have h2 := Hd.members.2.2.2.1
    unfold typed.maxMembers at h2
    omega
  · intro m hm u hu c hc
    obtain ⟨mm, hmm, rfl⟩ := (hmem m).1 hm
    exact Nat.lt_of_le_of_lt ((memberD_plain Hd mm hmm).2.1 u hu c hc).2.1 (by omega)
  · have hnd := members_ids_nodup Hd hU
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd
    refine hnd.imp_of_mem ?_
    intro a b ha hb hab u hua hub
    obtain ⟨ma, hma, rfl⟩ := (hmem a).1 ha
    obtain ⟨mb, hmb, rfl⟩ := (hmem b).1 hb
    simp only [memberD, List.mem_singleton] at hua hub
    apply hab
    rw [memberD_id, memberD_id, ← hua, ← hub]
  · exact (hperm.map _).nodup_iff.2 Hd.idsLow.1
  · intro id hid
    exact Hd.idsLow.2 id (hperm.subset hid)

end wf

end etcd_dist
end EtcdGrove
end Perennial
