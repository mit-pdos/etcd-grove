/-
**What a deployment writes in its discovery service** (pure; discovery, 2026-12-28): the cluster's size, and each member's registration,
`name=http://peer` at the key of its id. The table is a discovery cluster's (`disc.TableOk`), so every state of the service's KV obeys
the law of its data (`disc.discLaw_of_puts`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DiscoveryPuts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberSplit
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MainDiscoverySize
public import Proof.go_etcd_io.etcd.server.v3.features.FlagGates
public import Proof.strconv.FormatIntDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace disc

open go_etcd_io.etcd.server.v3.etcdserver etcd_dist_client path

variable [GooseExts]

/-- The key member `m` of the cluster `tok` registers at. -/
def regKey (tok : GoString) (m : Member) : GoString :=
  v3discovery.memberKey tok (types.idStr (memberId (go!"http://" ++ m.peer) tok))

/-- What member `m` registers: its part of `--initial-cluster`. -/
def regVal (m : Member) : GoString := types.clusterStr [(m.name, go!"http://" ++ m.peer)]

/-- **What the deployment writes in its discovery service.** -/
def table (d : Deployment) : List (GoString × GoString) :=
  (v3discovery.sizeKey d.token, discSizeVal d) :: d.members.map fun m => (regKey d.token m, regVal m)

theorem size_mem (d : Deployment) : (v3discovery.sizeKey d.token, discSizeVal d) ∈ table d := List.mem_cons_self

theorem reg_mem (d : Deployment) {m : Member} (hm : m ∈ d.members) : (regKey d.token m, regVal m) ∈ table d :=
  List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, hm, rfl⟩)

/-! ## The keys, for a plain token -/

theorem nameOk_plain {n : GoString} (h : typed.nameOk n = true) : plainSeg n := by
  unfold typed.nameOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun c hc => ⟨?_, ?_⟩⟩ <;> rintro rfl <;> have := h.2 _ hc <;> revert this <;> decide

theorem clusterPfx_eq {tok : GoString} (h : plainSeg tok) : v3discovery.clusterPfx tok = go!"/_etcd/registry/" ++ tok := by
  unfold v3discovery.clusterPfx
  rw [joinModel_pair _ _ h, show cleanModel go!"/_etcd/registry" = go!"/_etcd/registry" by decide]
  unfold appSeg
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  rfl

theorem memberPfx_eq {tok : GoString} (h : plainSeg tok) :
    v3discovery.memberPfx tok = go!"/_etcd/registry/" ++ tok ++ go!"/members" := by
  have hc : cleanModel (v3discovery.clusterPfx tok) = v3discovery.clusterPfx tok := by
    unfold v3discovery.clusterPfx
    exact cleanModel_joinModel _ (by simp [h.1])
  have hl : 2 ≤ (v3discovery.clusterPfx tok).length := by
    rw [clusterPfx_eq h, List.length_append]; have : (go!"/_etcd/registry/" : GoString).length = 16 := by decide
    omega
  unfold v3discovery.memberPfx
  rw [joinModel_pair _ _ (by decide : plainSeg (go!"members" : GoString)), hc]
  unfold appSeg
  rw [ite_eq_right (by intro e; rw [e] at hl; simp at hl), ite_eq_right (by intro e; rw [e] at hl; simp at hl), clusterPfx_eq h]
  simp only [List.append_assoc]
  rfl

theorem sizeKey_eq {tok : GoString} (h : plainSeg tok) : v3discovery.sizeKey tok = discSizeKey tok := by
  have hc : cleanModel (v3discovery.clusterPfx tok) = v3discovery.clusterPfx tok := by
    unfold v3discovery.clusterPfx
    exact cleanModel_joinModel _ (by simp [h.1])
  have hl : 2 ≤ (v3discovery.clusterPfx tok).length := by
    rw [clusterPfx_eq h, List.length_append]; have : (go!"/_etcd/registry/" : GoString).length = 16 := by decide
    omega
  have hne : v3discovery.clusterPfx tok ≠ [] := by intro e; rw [e] at hl; simp at hl
  have hp1 : plainSeg (go!"_config" : GoString) := by decide
  have hp2 : plainSeg (go!"size" : GoString) := by decide
  have hcfg : (go!"_config/size" : GoString) = go!"_config" ++ [slash] ++ go!"size" := by decide
  unfold v3discovery.sizeKey joinModel
  rw [ite_eq_right (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)]
  simp only [joinBuf, List.length_nil, Nat.lt_irrefl, gt_iff_lt, false_or, if_false, List.nil_append, ne_eq, hne, not_false_eq_true,
    if_true, show 0 < (v3discovery.clusterPfx tok).length by omega, true_or]
  rw [hcfg, ← List.append_assoc, ← List.append_assoc, cleanModel_snoc _ _ (by simp) hp2, cleanModel_snoc _ _ hne hp1, hc]
  have h1 : appSeg (v3discovery.clusterPfx tok) go!"_config" = v3discovery.clusterPfx tok ++ [slash] ++ go!"_config" := by
    unfold appSeg
    rw [ite_eq_right (by intro e; rw [e] at hl; simp at hl), ite_eq_right (by intro e; rw [e] at hl; simp at hl)]
  have h2 : 2 ≤ (v3discovery.clusterPfx tok ++ [slash] ++ go!"_config" : GoString).length := by
    simp only [List.length_append]; omega
  rw [h1]
  unfold appSeg
  rw [ite_eq_right (by intro e; rw [e] at h2; simp at h2), ite_eq_right (by intro e; rw [e] at h2; simp at h2), clusterPfx_eq h]
  unfold discSizeKey
  simp only [List.append_assoc]
  rfl

/-- The size's key is not a registration's. -/
theorem sizeKey_notReg {tok : GoString} (h : plainSeg tok) : ¬ v3discovery.memberPfx tok <+: v3discovery.sizeKey tok := by
  rw [sizeKey_eq h, memberPfx_eq h]
  unfold discSizeKey
  rw [List.prefix_append_right_inj]
  decide

/-! ## The bytes -/

theorem byte_notSpace : ∀ c : w8, 33 ≤ c.toNat → c.toNat < 128 →
    uint.Z c < 0x80 ∧ _root_.Perennial.strings.isAsciiSpace c = false := by decide

theorem nameOk_byte {n : GoString} (h : typed.nameOk n = true) : ∀ c ∈ n, 33 ≤ c.toNat ∧ c.toNat < 128 ∧ c.toNat ≠ 44 ∧ c.toNat ≠ 61 := by
  unfold typed.nameOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro c hc
  have := h.2 c hc
  omega

/-- `TrimSpace` of a text whose first and last bytes are not spaces. -/
theorem trim_of_ends {a b : GoString} (ha : a ≠ []) (hb : b ≠ []) (h1 : ∀ c ∈ a, 33 ≤ c.toNat ∧ c.toNat < 128)
    (h2 : ∀ c ∈ b, 33 ≤ c.toNat ∧ c.toNat < 128) (x : GoString) :
    _root_.Perennial.strings.trimSpace (a ++ x ++ b) = a ++ x ++ b := by
  obtain ⟨c, a, rfl⟩ := List.exists_cons_of_ne_nil ha
  have hl := List.dropLast_concat_getLast hb
  refine trimSpace_ends _ c (b.getLast hb) (by simp) ?_ ?_ ?_
  · rw [List.getLast?_append, List.getLast?_eq_some_getLast hb]; rfl
  · have := h1 c (by simp); exact byte_notSpace c this.1 this.2
  · have := h2 _ (List.getLast_mem hb); exact byte_notSpace _ this.1 this.2

theorem idStr_byte (id : w64) : ∀ c ∈ types.idStr id, 33 ≤ c.toNat ∧ c.toNat < 128 := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := types.hexNatF_digits _ _ c hc
  have := types.hexDigit_range d hd
  omega

theorem regVal_eq (m : Member) : regVal m = m.name ++ go!"=" ++ (go!"http://" ++ m.peer) := by
  unfold regVal
  rw [types.clusterStr_single]; rfl

omit [GooseExts] in
theorem nodup_map_inj {α β : Type _} (f : α → β) : ∀ (l : List α), (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, h, _, _ => by simp at h
  | x :: l, h, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', e.symm⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, ha', e⟩) h.1
    · exact nodup_map_inj f l h.2 ha' hb' e

variable [GooseSemantics] [GooseInterp] [GoGlobalContext]

/-- **The deployment's table is a discovery cluster's.** -/
theorem table_ok {d : Deployment} (Hd : d.WellFormed) (hdisc : d.discovery ≠ []) :
    TableOk d.token (W64 d.members.length) (table d) := by
  have htok : plainSeg d.token := nameOk_plain (Hd.2 hdisc).2.1
  obtain ⟨hne, -, hname, hlen, hnlen⟩ := Hd.members
  have hmax : d.members.length ≤ 1000 := by simpa [typed.maxMembers] using hlen
  have hpos : 0 < d.members.length := List.length_pos_iff.2 hne
  have hsz : sint.Z (W64 d.members.length) = d.members.length := by word
  have hpeer : ∀ m ∈ d.members, Net.addrOk m.peer = true := fun m hm =>
    Hd.addrs.2 _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, by simp [Member.addrs]⟩))
  have htlen : d.token.length ≤ 255 := by
    obtain ⟨⟨t, he, hw⟩, -⟩ := Hd
    have := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [he.2.1] at this
    simpa [typed.maxLen] using this
  have hnot : ∀ m ∈ d.members, regKey d.token m ≠ v3discovery.sizeKey d.token := fun m _ he =>
    sizeKey_notReg htok (he ▸ v3discovery.memberKey_pfx d.token _)
  have hkey : ∀ m ∈ d.members, ∀ m' ∈ d.members, regKey d.token m = regKey d.token m' → m = m' := by
    intro m hm m' hm' he
    unfold regKey at he
    rw [v3discovery.memberKey_eq, v3discovery.memberKey_eq, List.append_assoc, List.append_assoc] at he
    have hid := types.idStr_inj _ _ (List.append_cancel_left (List.append_cancel_left he))
    have hnd : (d.members.map fun m => memberId (go!"http://" ++ m.peer) d.token).Nodup := Hd.idsNodup.1
    exact nodup_map_inj _ _ hnd hm hm' hid
  refine ⟨?_, ?_, ?_, ⟨by rw [hsz]; omega, by rw [hsz]; omega⟩, ?_⟩
  · intro p hp q hq he
    rcases List.mem_cons.1 hp with rfl | hp <;> rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hq
      exact absurd he.symm (hnot m hm)
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
      exact absurd he (hnot m hm)
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
      obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hq
      rw [hkey m hm m' hm' he]
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · have h1 := v3discovery.sizeKey_length d.token
      have h2 := fmtInt_length_le (W64 d.members.length) (W64 10)
      unfold etcdKeyMax discSizeVal
      constructor <;> simp only <;> omega
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
      have h1 := v3discovery.memberKey_length d.token (types.idStr (memberId (go!"http://" ++ m.peer) d.token))
      have h2 := types.idStr_length (memberId (go!"http://" ++ m.peer) d.token)
      have h3 := (Hd.urlBounds m hm).2.2.1
      have h4 := hnlen m hm
      unfold typed.maxNameLen at h4
      have h5 : (go!"=" : GoString).length = 1 := rfl
      constructor
      · unfold etcdKeyMax regKey; simp only; omega
      · have h6 : (m.name ++ go!"=" ++ (go!"http://" ++ m.peer) : GoString).length =
            m.name.length + (go!"=" : GoString).length + (go!"http://" ++ m.peer : GoString).length := by
          rw [List.length_append, List.length_append]
        simp only [regVal_eq]
        rw [h6, h5]
        unfold etcdKeyMax
        unfold etcdURLLenMax at h3
        omega
  · intro p hp hpfx
    rcases List.mem_cons.1 hp with rfl | hp
    · exact absurd hpfx (sizeKey_notReg htok)
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
      have hplain := addrOk_plainPeerURL (hpeer m hm)
      have hnm := nameOk_byte (hname m hm)
      refine ⟨?_, ?_, [(m.name, go!"http://" ++ m.peer)], by simp, rfl, ?_⟩
      · simp only
        unfold regKey
        rw [v3discovery.memberKey_eq, memberPfx_eq htok, show (go!"/_etcd/registry/" : GoString) = go!"/" ++ go!"_etcd/registry/" by decide]
        have := trim_of_ends (a := go!"/") (b := types.idStr (memberId (go!"http://" ++ m.peer) d.token)) (by decide)
          (types.idStr_plain _).1 (by decide) (idStr_byte _) (go!"_etcd/registry/" ++ d.token ++ go!"/members" ++ [slash])
        simpa only [List.append_assoc] using this
      · simp only [regVal_eq]
        have hpb : ∀ c ∈ (m.peer : GoString), 33 ≤ c.toNat ∧ c.toNat < 128 := by
          intro c hc
          rcases addrOk_bytes (hpeer m hm) c hc with h | h | h
          · omega
          · omega
          · unfold Net.isDigit at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
        have hpn : (m.peer : GoString) ≠ [] := by
          rintro h; have := hpeer m hm; rw [h] at this; revert this; decide
        have := trim_of_ends (a := m.name) (b := m.peer) (nameOk_plain (hname m hm)).1 hpn (fun c hc => ⟨(hnm c hc).1, (hnm c hc).2.1⟩)
          hpb (go!"=" ++ go!"http://")
        simpa only [List.append_assoc] using this
      · intro e he
        rw [List.mem_singleton.1 he]
        refine ⟨fun h => ?_, fun h => ?_, hplain⟩
        · exact (hnm _ h).2.2.1 (by decide)
        · exact (hnm _ h).2.2.2 (by decide)
  · intro p hp hk
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
      exact absurd hk (hnot m hm)

end disc
end etcd_dist
end EtcdGrove
end Perennial
