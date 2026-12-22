/- Lean-first (no Rocq counterpart).

`config(d)`: QuePaxa's configuration of the deployment `d` (`configuration.InstanceConfig`): replica
`i + 1` (name `"i+1"`) at server `i`'s proxy's host with its proxy's and its recorder's ports, and
client `c` (name `"21+c"`) at client `c`'s QuePaxa address; the strings come from splitting each
(valid) address at its colon (`split_addrOk`). The model, `peersCfgD D`/`clientsCfgD D`, is what the
replica's proofs read the configuration as.
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.Digits
public import QuePaxa.Proof.raxos.examples.quepaxanet.DeployRepr
public import QuePaxa.Proof.raxos.examples.quepaxanet.AddrFacts

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace quepaxa_dist

section model
variable [GooseExts]

/-- Server `i`'s configured entry: replica `i + 1` at its proxy's host, its proxy's and its
recorder's ports. -/
def peerCfg (i : Nat) (s : ServerAddrs) : raxos.configuration.ReplicaInstance :=
  ⟨raxos.opid.bstr (toString (i + 1)), hostOf s.proxy, fmt.decimalNat (portNat s.proxy),
    fmt.decimalNat (portNat s.recorder)⟩

/-- Client `c`'s configured entry: name `21 + c` at its QuePaxa address. -/
def clientCfg (c : Nat) (a : ClientAddrs) : raxos.configuration.ClientInstance :=
  ⟨raxos.opid.bstr (toString (21 + c)), hostOf a.client, fmt.decimalNat (portNat a.client)⟩

/-- The configured replicas (`config(d)`'s `Peers`), server `i`'s at `i`. -/
def Deployment.peersCfg (D : Deployment) : List raxos.configuration.ReplicaInstance :=
  D.servers.mapIdx peerCfg

/-- The configured clients (`config(d)`'s `Clients`), client `c`'s at `c`. -/
def Deployment.clientsCfg (D : Deployment) : List raxos.configuration.ClientInstance :=
  D.clients.mapIdx clientCfg

theorem Deployment.peersCfg_length (D : Deployment) : D.peersCfg.length = D.ns := by
  simp [Deployment.peersCfg]

theorem Deployment.clientsCfg_length (D : Deployment) : D.clientsCfg.length = D.nc := by
  simp [Deployment.clientsCfg]

theorem Deployment.peersCfg_get (D : Deployment) (i : Nat) :
    D.peersCfg[i]? = D.servers[i]?.map (peerCfg i) := by
  simp [Deployment.peersCfg, List.getElem?_mapIdx]

theorem Deployment.clientsCfg_get (D : Deployment) (c : Nat) :
    D.clientsCfg[c]? = D.clients[c]?.map (clientCfg c) := by
  simp [Deployment.clientsCfg, List.getElem?_mapIdx]

theorem take_mapIdx_succ {α β : Type} (f : Nat → α → β) (l : List α) (k : Nat) (x : α)
    (h : l[k]? = some x) : (l.mapIdx f).take (k + 1) = (l.mapIdx f).take k ++ [f k x] := by
  rw [List.take_add_one, List.getElem?_mapIdx, h]; rfl

end model

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

/-- An `InstanceConfig` value holding `D`'s configuration (its slices persistent). -/
def cfgValD (D : Deployment) (cv : raxos.configuration.InstanceConfig) : IProp GF :=
  iprop(cv.Peers' ↦*□ D.peersCfg ∗ cv.Clients' ↦*□ D.clientsCfg)

instance cfgValD_persistent (D : Deployment) (cv : raxos.configuration.InstanceConfig) :
    Persistent (cfgValD (GF := GF) D cv) := by
  unfold cfgValD; infer_instance

end defs

end quepaxa_dist

namespace raxos.examples.quepaxanet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open quepaxa_dist

set_option goose.wp.extras true

private theorem w64_succ (k : Nat) : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
  rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]

/-- **`config(d)`**, every address of `D` valid: QuePaxa's configuration of `D`. -/
theorem config.wp_proof (v : raxos.examples.quepaxanet.Deployment) (D : quepaxa_dist.Deployment)
    (hok : ∀ a ∈ D.addrs, Net.addrOk a = true) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.examples.quepaxanet ∗ deployRepr v D }}
      (App (Val (@! raxos.examples.quepaxanet.config)) (Val #v))
    {{ (cfg : Loc), RET #cfg; ∃ cv, cfg ↦□ cv ∗ cfgValD D cv }} := by
  wp_start as #Hd
  iunfold deployRepr at Hd
  icases Hd with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hls Hlc
  wp_auto
  rename_i ki_ptr
  irename : (ki_ptr ↦ (_ : w64) : IProp GF) => ki
  -- the servers' entries
  ihave HI : (∃ (k : Nat) (kv : w64) (mv : raxos.examples.quepaxanet.ServerAddrs) (sl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "ki" ∷ ki_ptr ↦ kv ∗ "sv" ∷ sv_ptr ↦ mv ∗
      "Hcf" ∷ «$r0_ptr» ↦ ({ (zero_val raxos.configuration.InstanceConfig) with Peers' := sl }) ∗
      "Hsl" ∷ sl ↦* D.peersCfg.take k ∗
      "Hcap" ∷ ownSliceCap raxos.configuration.ReplicaInstance sl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.servers.length⌝ : IProp GF)
    $$ [i ki sv «$r0»]
  · ihave Hnil : (slice.nil ↦* ([] : List raxos.configuration.ReplicaInstance)) $$ []
    · iapply ownSlice_nil
    ihave Hncap : ownSliceCap raxos.configuration.ReplicaInstance slice.nil (DFrac.own 1) $$ []
    · iapply ownSliceCap_nil
    iexists 0, _, _, slice.nil
    simp only [List.take_zero]
    iframe
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < D.servers.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.servers[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    have hmem := D.mem_addrs_server (List.mem_of_getElem? hmm)
    have hpok := hok _ hmem.1
    have hrok := hok _ hmem.2.1
    wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int))) (D.servers.map ServerAddrs.val)
      DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    try wp_auto
    wp_apply strings.wp_Split mm.proxy go!":" (by decide) as %psl ⟨Hp, -⟩
    rw [split_addrOk hpok]
    try wp_auto
    wp_apply strings.wp_Split mm.recorder go!":" (by decide) as %qsl ⟨Hq, -⟩
    rw [split_addrOk hrok]
    try wp_auto
    have hkk : uint.nat (W64 (k : Int) + W64 1) = k + 1 := by word
    wp_apply wp_digits
    rw [hkk]
    ihave %Hplen := ownSlice_len _ _ _ $$ Hp
    ihave %Hqlen := ownSlice_len _ _ _ $$ Hq
    simp only [List.length_cons, List.length_nil] at Hplen Hqlen
    try wp_auto
    have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z psl.len := by constructor <;> word
    simp only [hb0, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index psl (sint.Z (W64 0)) _ _ (hostOf mm.proxy) hb0.1 $$ [Hp] as Hp
    · iframe Hp; ipureintro; rfl
    try wp_auto
    have hb1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z psl.len := by constructor <;> word
    simp only [hb1, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index psl (sint.Z (W64 1)) _ _ (fmt.decimalNat (portNat mm.proxy)) hb1.1
      $$ [Hp] as Hp
    · iframe Hp; ipureintro; rfl
    try wp_auto
    have hq1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z qsl.len := by constructor <;> word
    simp only [hq1, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index qsl (sint.Z (W64 1)) _ _ (fmt.decimalNat (portNat mm.recorder)) hq1.1
      $$ [Hq] as Hq
    · iframe Hq; ipureintro; rfl
    try wp_auto
    wp_apply wp_slice_literal (V := raxos.configuration.ReplicaInstance) [peerCfg k mm]
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlit, -⟩
    wp_apply (wp_slice_append (V := raxos.configuration.ReplicaInstance) sl _ _ [peerCfg k mm]
      (DFrac.own 1)) $$ [Hsl Hcap Hlit] as %s1 ⟨Hsl, Hcap, -⟩
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists (k + 1), _, _, s1
    rw [w64_succ]
    have ht : D.peersCfg.take (k + 1) = D.peersCfg.take k ++ [peerCfg k mm] :=
      take_mapIdx_succ _ _ _ _ hmm
    rw [ht]
    iframe
    ipureintro
    omega
  have hkl : k = D.servers.length := by word
  subst hkl
  rw [List.take_of_length_le (by simp [Deployment.peersCfg_length])]
  try wp_auto
  -- the clients' entries
  ihave HJ : (∃ (k : Nat) (kv : w64) (mv : raxos.examples.quepaxanet.ClientAddrs) (sl2 : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ kv ∗ "cl" ∷ cl_ptr ↦ mv ∗
      "Hcf" ∷ «$r0_ptr» ↦ ({ Peers' := sl, Clients' := sl2 } : raxos.configuration.InstanceConfig) ∗
      "Hcl" ∷ sl2 ↦* D.clientsCfg.take k ∗
      "Hccap" ∷ ownSliceCap raxos.configuration.ClientInstance sl2 (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.clients.length⌝ : IProp GF)
    $$ [i c cl Hcf]
  · ihave Hnil : (slice.nil ↦* ([] : List raxos.configuration.ClientInstance)) $$ []
    · iapply ownSlice_nil
    ihave Hncap : ownSliceCap raxos.configuration.ClientInstance slice.nil (DFrac.own 1) $$ []
    · iapply ownSliceCap_nil
    iexists 0, _, _, slice.nil
    simp only [List.take_zero]
    iframe
    ipureintro
    omega
  iapply wp_fupd
  wp_for HJ
  wp_if_destruct
  · have hk : k < D.clients.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.clients[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    have hmem := D.mem_addrs_client (List.mem_of_getElem? hmm)
    have hcok := hok _ hmem.1
    wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int))) (D.clients.map ClientAddrs.val)
      DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    try wp_auto
    wp_apply strings.wp_Split mm.client go!":" (by decide) as %psl ⟨Hp, -⟩
    rw [split_addrOk hcok]
    try wp_auto
    have hkk : uint.nat (W64 21 + W64 (k : Int)) = 21 + k := by word
    wp_apply wp_digits
    rw [hkk]
    ihave %Hplen := ownSlice_len _ _ _ $$ Hp
    simp only [List.length_cons, List.length_nil] at Hplen
    try wp_auto
    have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z psl.len := by constructor <;> word
    simp only [hb0, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index psl (sint.Z (W64 0)) _ _ (hostOf mm.client) hb0.1 $$ [Hp] as Hp
    · iframe Hp; ipureintro; rfl
    try wp_auto
    have hb1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z psl.len := by constructor <;> word
    simp only [hb1, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index psl (sint.Z (W64 1)) _ _ (fmt.decimalNat (portNat mm.client)) hb1.1
      $$ [Hp] as Hp
    · iframe Hp; ipureintro; rfl
    try wp_auto
    wp_apply wp_slice_literal (V := raxos.configuration.ClientInstance) [clientCfg k mm]
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlit, -⟩
    wp_apply (wp_slice_append (V := raxos.configuration.ClientInstance) sl2 _ _ [clientCfg k mm]
      (DFrac.own 1)) $$ [Hcl Hccap Hlit] as %s2 ⟨Hcl, Hccap, -⟩
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists (k + 1), _, _, s2
    rw [w64_succ]
    have ht : D.clientsCfg.take (k + 1) = D.clientsCfg.take k ++ [clientCfg k mm] :=
      take_mapIdx_succ _ _ _ _ hmm
    rw [ht]
    iframe
    ipureintro
    omega
  have hkl : k = D.clients.length := by word
  subst hkl
  rw [List.take_of_length_le (by simp [Deployment.clientsCfg_length])]
  try wp_auto
  ipersist Hcf
  ipersist Hsl
  ipersist Hcl
  iapply HΦ
  iexists _
  iframe Hcf
  unfold cfgValD
  iframe Hsl Hcl

end proof

end raxos.examples.quepaxanet

end Perennial
