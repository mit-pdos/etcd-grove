/-
vr's server machines (`vsrnet.go`'s `Server`, `runReplica`, `logger`, `replicas`, `Addrs`;
notes/dsv-vr.md), ported from dsverify-lab `examples/vr/proof/VsrProof/Top/{Serve,NewProof,Shares}.lean`
(`wp_runReplica`, `wp_serve`, `wp_Server`, `logger.wp_proof`, `replicas.wp_proof`, `serverRes`).

* `srvShare γ id`: server machine `id`'s share of the start (the lab's `serverRes`): the protocols
  of the go-vsr addresses (`VsrWire.protos γ`) and of the configuration addresses (`confProtos γ`),
  the ghost layer's invariants, and replica `id - 1`'s initial model state (used only if `id ≤ N`:
  the start gives it to every server machine, N being chosen later by the orchestrator, as the lab).
  No address token: the net extension's `addrTok` is the pure `addrOk`, which `addrProto` holds.
* The driver's codec registered (`encoding.json.codecSet`, the lab's `registerJSON`) comes from
  `RegisterJSON()`'s call (`RegisterJSON.spec`, `KitLib.lean`), from the machine's boot resource
  `codecFresh`. The
  frame-decoder hook set (`events.frameDecoderSet`) and `network.ErrNoConn`'s value are the
  package facts of `vsrwire` (which the driver links) and `network` (`kit_frameDecoderSet`,
  `Conf.lean`).
* The `log/slog` hypotheses (no model here) are `Spec/log/slog/Logger.lean`'s; `logger()`,
  `Addrs()`, `RegisterJSON()` are `KitLib.lean`'s.
* `replicaID.spec`/`wp_proof`: server `i`'s replica ID, `VsrWire.rid i`: the members parsed, sorted
  (`sort.Sort(ipv4port.ByLess)`: a permutation sorted by rank, so the member at `j` has rank `j`,
  `ipv4port.rank_sorted`), and the position of server `i`'s address found.
* `runReplica.spec`/`wp_proof`: replica `id - 1 < N` at `Addrs()[NC + id]`, the configuration's
  replicas its members; the event loop forever (`RET; False`).
* `Server.spec`/`wp_proof`: `waitConf` (`confOk γ`: N with `fact γ (.size N)`), `runReplica` if
  `id ≤ N`, then the sleep loop forever.
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.KitLib
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.replica
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.network
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.events
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.vsrkv
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.time
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.json
public import Perennial.Spec.time.Sleep
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.ServerProofDefs
public import Perennial.Proof.sort.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open VsrModel VsrGhost

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

attribute [local instance] Perennial.github_com.tangledbytes.go_vsr.examples.vsrnet.jsonCodec

/-! ## The server machine's share -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

end defs

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
variable [π : NetProtoGS] [encoding.json.DecoderRep GF]

end defs2

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
variable [π : NetProtoGS]
variable [encoding.json.DecoderRep GF] [encoding.json.EncoderRep GF]
variable [vw_sem : github_com.tangledbytes.go_vsr.examples.vsrwire.Assumptions]

local notation "kpkg" => pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet

set_option goose.wp.extras true

private theorem w64_succ (k : Nat) : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
  rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]

private theorem set_fill {A : Type} (ls : List A) (n : Nat) (z x : A) (hk : ls.length < n) :
    (ls ++ List.replicate (n - ls.length) z).set ls.length x =
      (ls ++ [x]) ++ List.replicate (n - (ls.length + 1)) z := by
  obtain ⟨m, hm⟩ : ∃ m, n - ls.length = m + 1 := ⟨n - ls.length - 1, by omega⟩
  rw [hm, show n - (ls.length + 1) = m by omega, List.replicate_succ, List.set_append_right _ _
    (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, List.append_assoc, List.singleton_append]

set_option maxRecDepth 20000 in
theorem replicaID.wp_proof
    (wp_FromHostPort : pkg.ipv4port.IPv4Port.FromHostPort.spec (GF := GF) (hG := hG))
    (wp_sorter : pkg.ipv4port.ByLess.sorter.spec (GF := GF) (hG := hG))
    (wp_String_ptr : pkg.ipv4port.IPv4Port.String_ptr.spec (GF := GF) (hG := hG)) :
    replicaID.spec (GF := GF) (hG := hG) := by
  intro i hi v
  have hi' : i < VsrWire.Cfg.cfgD.servers.length := hi
  wp_start as #Hd
  have hwf := VsrWire.Cfg.cfgWF
  have hns : VsrWire.Cfg.cfgD.ns ≤ 255 := hwf.ns_le
  ihave #Hd' := Hd
  iunfold vr_dist.deployRepr at Hd'
  icases Hd' with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  have hml : VsrWire.members.length = VsrWire.Cfg.cfgD.servers.length := by
    simp [VsrWire.members, vr_dist.Deployment.members]
  wp_auto
  wp_apply (wp_slice_make2 (V := pkg.ipv4port.IPv4Port) v.Servers'.len) as %psl ⟨Hps, -⟩
  · ipureintro; omega
  rw [← Hls.1]
  -- the members parsed into `ls`, in the deployment's order
  ihave HI : (∃ (k : Nat) (ls : List pkg.ipv4port.IPv4Port),
      "j" ∷ j_ptr ↦ W64 k ∗
      "Hps" ∷ psl ↦* (ls ++ List.replicate (VsrWire.Cfg.cfgD.servers.length - k)
        (zero_val pkg.ipv4port.IPv4Port)) ∗
      "Hls" ∷ ([∗list] w ∈ ls, ∃ a : GoString, ⌜a ∈ VsrWire.members⌝ ∗ pkg.ipv4port.ipCfg w a) ∗
      "%Hk" ∷ ⌜k ≤ VsrWire.Cfg.cfgD.servers.length ∧ ls.length = k ∧
        ls.map (·.str') = VsrWire.members.take k⌝ : IProp GF)
    $$ [j Hps]
  · iexists 0, ([] : List pkg.ipv4port.IPv4Port)
    simp only [List.nil_append, Nat.sub_zero]
    iframe
    isplitl []
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
    ipureintro
    exact ⟨by omega, rfl, by simp⟩
  wp_for HI
  obtain ⟨Hk1, Hk2, Hk3⟩ := Hk
  wp_if_destruct
  · have hk : k < VsrWire.Cfg.cfgD.servers.length := by word
    rw [if_pos ⟨by word, by word⟩]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨sv, hsv⟩ : ∃ sv, VsrWire.Cfg.cfgD.servers[k]? = some sv :=
      ⟨_, List.getElem?_eq_getElem hk⟩
    icases ownSlice_elem_acc (sint.Z (W64 (k : Int))) sv.val v.Servers' DFrac.discard
      (VsrWire.Cfg.cfgD.servers.map vr_dist.ServerAddrs.val) (by word)
      (by rw [hsk, List.getElem?_map, hsv]; rfl) $$ Hs
      with ⟨Hel, -⟩
    iStructNamed Hel
    wp_auto
    have hmk : VsrWire.members[k]? = some sv.vsr := by
      simp [VsrWire.members, vr_dist.Deployment.members, List.getElem?_map, hsv]
    have hmem : sv.vsr ∈ VsrWire.members := List.mem_of_getElem? hmk
    ihave %Hlps := ownSlice_len _ _ _ $$ Hps
    rw [List.length_append, List.length_replicate] at Hlps
    rw [if_pos ⟨by word, by word⟩]
    icases ownSlice_elem_acc (sint.Z (W64 (k : Int))) (zero_val pkg.ipv4port.IPv4Port) psl
      (DFrac.own 1)
      (ls ++ List.replicate (VsrWire.Cfg.cfgD.servers.length - k) (zero_val pkg.ipv4port.IPv4Port))
      (by word)
      (by rw [hsk, List.getElem?_append_right (by omega), Hk2, Nat.sub_self,
        List.getElem?_replicate, if_pos (by omega)]) $$ Hps with ⟨He, Hps⟩
    wp_apply (wp_FromHostPort _ _ sv.vsr (VsrWire.members_sub _ hmem)) $$ [He]
      as ⟨%pv, He, #Hp⟩
    · iexact He
    ihave %Hpv := pkg.ipv4port.ipCfg_str pv sv.vsr $$ Hp
    ihave Hps := Hps $$ He
    wp_for_post
    iframe
    iexists (k + 1), ls ++ [pv]
    rw [w64_succ, hsk, ← Hk2, set_fill _ _ _ _ (by omega)]
    iframe
    isplitl []
    · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
      iexists sv.vsr; iframe Hp; ipureintro; exact hmem
    ipureintro
    refine ⟨by omega, by simp, ?_⟩
    rw [List.map_append, Hk3, Hk2, List.take_add_one, hmk]
    simp only [List.map_cons, List.map_nil, Option.toList_some]
    exact congrArg (fun x => _ ++ [x]) Hpv.1
  have hkl : k = VsrWire.Cfg.cfgD.servers.length := by word
  subst hkl
  rw [Nat.sub_self, List.replicate_zero, List.append_nil]
  have hlsm : ls.map (·.str') = VsrWire.members := by rw [Hk3, ← hml, List.take_length]
  try wp_auto
  ihave #Hsorter := wp_sorter psl $$ []
  · iPkgInit
  wp_apply (sort.wp_Sort (GF := GF) ⟨pkg.ipv4port.ByLess.ty, #psl⟩ (pkg.ipv4port.cfgList psl)
      pkg.ipv4port.rankLt pkg.ipv4port.ByLess.swo ls) $$ [Hps Hls] as %ps' Hpost
  · iframe Hsorter
    unfold pkg.ipv4port.cfgList
    isplitl [Hps Hls]
    · isplitl [Hps]
      · iexact Hps
      · iexact Hls
    ipureintro
    have : ls.length ≤ 255 := by rw [Hk2]; exact hns
    omega
  iNamed Hpost
  unfold pkg.ipv4port.cfgList
  icases Hxs with ⟨Hsl, -⟩
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  ihave %Hlps := ownSlice_len _ _ _ $$ Hsl
  -- the members, sorted
  have hL : (ps'.map (·.str')).Perm VsrWire.members := by
    rw [← hlsm]; exact (Hperm.map _).symm
  have hlen' : ps'.length = VsrWire.Cfg.cfgD.servers.length := by
    rw [← Hperm.length_eq, Hk2]
  have hrank : ∀ (j : Nat) (w : pkg.ipv4port.IPv4Port), ps'[j]? = some w →
      pkg.ipv4port.rank w.str' = j := by
    intro j w hw
    refine pkg.ipv4port.rank_sorted (ps'.map (·.str')) hL ?_ j w.str' (by simp [hw])
    intro a b xa xb ha hb hab
    rw [List.getElem?_map] at ha hb
    obtain ⟨wa, hwa, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨wb, hwb, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact Hsorted a b wa wb hwa hwb hab
  -- server `i`'s address
  obtain ⟨sa, hsa⟩ : ∃ sa, VsrWire.Cfg.cfgD.servers[i]? = some sa :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  have hme : VsrWire.members.getD i [] = sa.vsr := by
    simp [VsrWire.members, vr_dist.Deployment.members, List.getD_eq_getElem?_getD, hsa]
  have hmem : sa.vsr ∈ ps'.map (·.str') := hL.symm.subset (by
    rw [← hme, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hml]; exact hi)]
    exact List.getElem_mem _)
  ihave HJ : (∃ (j : Nat), "j" ∷ j_ptr ↦ W64 j ∗
      "%Hj" ∷ ⌜j ≤ ps'.length ∧ ∀ (j' : Nat) (w : pkg.ipv4port.IPv4Port), j' < j →
        ps'[j']? = some w → w.str' ≠ sa.vsr⌝ : IProp GF)
    $$ [j]
  · iexists 0
    iframe
    ipureintro
    exact ⟨by omega, fun j' _ h => absurd h (by omega)⟩
  wp_for HJ
  obtain ⟨Hj1, Hj2⟩ := Hj
  wp_if_destruct
  · have hj : j < ps'.length := by word
    obtain ⟨w, hw⟩ : ∃ w, ps'[j]? = some w := ⟨_, List.getElem?_eq_getElem hj⟩
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    rw [if_pos ⟨by word, by word⟩]
    icases ownSlice_elem_acc (sint.Z (W64 (j : Int))) w psl DFrac.discard ps' (by word)
      (by rw [hsj]; exact hw) $$ Hsl with ⟨Hel, -⟩
    wp_auto
    ihave #Hip : isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.ipv4port $$ []
    · iPkgInit
    wp_apply (wp_String_ptr _ _ w) $$ [$Hel] as -
    rw [if_pos ⟨by word, by word⟩]
    icases ownSlice_elem_acc (sint.Z (W64 (i : Int))) sa.val v.Servers' DFrac.discard
      (VsrWire.Cfg.cfgD.servers.map vr_dist.ServerAddrs.val) (by word)
      (by rw [show (sint.Z (W64 (i : Int))).toNat = i by word, List.getElem?_map, hsa]; rfl)
      $$ Hs with ⟨Hsa, -⟩
    iStructNamed Hsa
    wp_auto
    wp_if_destruct
    · -- found: position `j`, the rank of server `i`'s address
      have hr := hrank j w hw
      rw [Hif] at hr
      have hid : VsrWire.rid i = j := by unfold VsrWire.rid; rw [hme]; exact hr
      rw [hid]
      wp_for_post
      iapply HΦ
      itrivial
    · wp_for_post
      iframe
      iexists (j + 1)
      rw [w64_succ]
      iframe
      ipureintro
      refine ⟨by omega, fun j' w' hj' hw' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
      · exact Hj2 j' w' hj' hw'
      · rw [hw] at hw'; cases hw'; assumption
  · exfalso
    have hjl : j = ps'.length := by word
    subst hjl
    obtain ⟨k, hk⟩ := List.getElem_of_mem hmem
    simp only [List.length_map, List.getElem_map] at hk
    obtain ⟨hk1, hk2⟩ := hk
    exact Hj2 k _ hk1 (List.getElem?_eq_getElem hk1) hk2

theorem runReplica.wp_proof
    (wp_New : log.slog.New.spec (GF := GF) (hG := hG))
    (wp_Discard : log.slog.DiscardHandler.load_spec (GF := GF) (hG := hG))
    (codec_ok : examples.vsrnet.codecOk (GF := GF) (hG := hG))
    (wp_RegisterJSON : RegisterJSON.spec (GF := GF) (hG := hG))
    (wp_NewTCP : pkg.network.NewTCP.spec (GF := GF) (hG := hG))
    (wp_TCP_Run : pkg.network.TCP.Run.spec (GF := GF) (hG := hG))
    (wp_Recv : pkg.network.TCP.Recv.spec (GF := GF) (hG := hG))
    (wp_StoreNew : vsrkv.New.spec (GF := GF) (hG := hG))
    (wp_Handle_value : vsrkv.Store.Handle_value.spec (GF := GF) (hG := hG))
    (wp_NewReal : pkg.time.NewReal.spec (GF := GF) (hG := hG))
    (wp_ReplicaNew : pkg.replica.New.spec (GF := GF) (hG := hG))
    (wp_Run : pkg.replica.Replica.Run.spec (GF := GF) (hG := hG))
    (wp_Submit : pkg.replica.Replica.Submit.spec (GF := GF) (hG := hG))
    (wp_replicaID : replicaID.spec (GF := GF) (hG := hG)) :
    runReplica.spec (GF := GF) (hG := hG) := by
  intro γ i n h r hconf hi v
  wp_start as ⟨#Hd, #Hprotos, #HsysI, #HregI, Hrep, #Hsize, Hfr⟩
  have hwf := VsrWire.Cfg.cfgWF
  have hns : VsrWire.Cfg.cfgD.ns ≤ 255 := hwf.ns_le
  ihave #Hfd := kit_frameDecoderSet $$ []
  · iPkgInit
  have hk := codec_ok
  unfold examples.vsrnet.codecOk at hk
  ihave #Hkit := hk
  ihave #HnP : pkg.network.netProtos γ $$ [Hprotos]
  · unfold pkg.network.netProtos; iexact Hprotos
  ihave #Hd' := Hd
  iunfold vr_dist.deployRepr at Hd'
  icases Hd' with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  have hsl : i < VsrWire.Cfg.cfgD.servers.length := hi
  wp_auto
  wp_apply wp_RegisterJSON $$ [Hfr] as #Hset
  · iframe
  have hb : 0 ≤ sint.Z (W64 (i : Int)) ∧ sint.Z (W64 (i : Int)) < sint.Z v.Servers'.len := by
    constructor <;> word
  rw [ite_eq_left hb]
  obtain ⟨sa, hsa⟩ : ∃ sa, VsrWire.Cfg.cfgD.servers[i]? = some sa := ⟨_, List.getElem?_eq_getElem hsl⟩
  icases ownSlice_elem_acc (sint.Z (W64 (i : Int))) sa.val v.Servers' DFrac.discard
    (VsrWire.Cfg.cfgD.servers.map vr_dist.ServerAddrs.val) hb.1
    (by rw [show (sint.Z (W64 (i : Int))).toNat = i by word, List.getElem?_map, hsa]; rfl)
    $$ Hs with ⟨#Hsa, -⟩
  icases (ServerAddrs.ServerAddrs_access_load_VSR (GF := GF) _ sa.val DFrac.discard).access_strict $$ Hsa with ⟨Hf, -⟩
  wp_auto
  have hmemb : sa.vsr ∈ VsrWire.members := by
    show sa.vsr ∈ VsrWire.Cfg.cfgD.servers.map vr_dist.ServerAddrs.vsr
    exact List.mem_map_of_mem (List.mem_of_getElem? hsa)
  have hmem : sa.vsr ∈ VsrWire.addrs := VsrWire.members_sub _ hmemb
  ihave #Hnet : isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.network $$ []
  · iPkgInit
  wp_apply (wp_NewTCP examples.vsrnet.scanF sa.vsr γ hmem) as %tcp ⟨#Htcp, Hts⟩
  · iframe #
  wp_apply wp_StoreNew as %st Hst
  ihave #Hh := wp_Handle_value st $$ []
  · iPkgInit
  wp_apply (heartbeatMs.wp_proof _ (by have := hconf.2.1; word)) as %hb -
  wp_apply wp_NewReal as %rl %Hrl
  wp_apply (wp_replicaID i hi v) $$ []
  · iframe #
  wp_apply (replicas.wp_proof v VsrWire.Cfg.cfgD) $$ [] as %ms Hms
  · iframe #
  wp_apply (logger.wp_proof wp_New wp_Discard) as %lg #Hlg
  have hmsl : VsrWire.Cfg.cfgD.members.length = n := by
    rw [hconf.1]; simp [vr_dist.Deployment.members]
  have hrid : VsrWire.rid i < VsrWire.Cfg.cfgD.ns := VsrWire.rid_lt hi
  have hid : uint.nat (W64 (VsrWire.rid i : Int)) = VsrWire.rid i := by word
  ihave #Hrp : isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.replica $$ []
  · iPkgInit
  wp_apply (wp_ReplicaNew examples.vsrnet.scanF
    ⟨hb * W64 1000000, methods (go.GoType.PointerType vsrkv.Store.ty) go!"Handle" #st,
      interface.mkOk (go.GoType.PointerType pkg.network.TCP.ty) #tcp,
      interface.mkOk (go.GoType.PointerType pkg.time.Real.ty) #rl, W64 (VsrWire.rid i : Int),
      ms, lg⟩ γ n (VsrWire.rid i) tcp sa.vsr (DFrac.own 1) _
      (vsrkv.isStore st) hid (by rw [hconf.1]; exact hrid) hmsl (by rw [hconf.1]; omega)
      (fun a ha => ha) rfl Hrl) $$ [Hts Hst Hrep Hms]
    as %rp ⟨-, Hrp⟩
  · iframe; iframe #
  have hget : VsrWire.addrs[VsrWire.addrs.idxOf sa.vsr]? = some sa.vsr := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
  ihave #Hps := Hprotos
  iunfold VsrWire.protos at Hps
  ihave #Hpa := (BigSepL.bigSepL_lookup (PROP := IProp GF)
    (Φ := fun _ a => addrProto (Gg := hG.goose_globalGS) a (VsrWire.protoOf γ) (VsrWire.protoOf γ))
    hget) $$ Hps
  iunfold addrProto at Hpa
  icases Hpa with ⟨%γa, -, -, #Htok, -⟩
  wp_apply wp_fork $$ []
  · wp_apply (wp_TCP_Run tcp γ sa.vsr) as %e -
    · iframe; iframe #
    itrivial
  have hRun := wp_Run
  wp_for
  wp_apply (wp_Recv tcp γ sa.vsr) $$ [] as %ev %ok Hev
  · iframe #
  cases ok
  case true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply (wp_Submit rp γ (VsrWire.rid i) tcp ev) $$ [Hrp Hev] as Hrp
    · iframe
    wp_apply (hRun rp γ (VsrWire.rid i) tcp) $$ [Hrp] as Hrp
    · iframe
    wp_for_post
    iframe
  wp_auto
  wp_apply (hRun rp γ (VsrWire.rid i) tcp) $$ [Hrp] as Hrp
  · iframe
  wp_apply time.wp_Sleep
  wp_for_post
  iframe

theorem Server.wp_proof
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_waitConf : waitConf.spec (GF := GF) (hG := hG))
    (wp_runReplica : runReplica.spec (GF := GF) (hG := hG)) :
    Server.spec (GF := GF) (hG := hG) := by
  intro γ i v hi
  wp_start as ⟨#Hd, Hsh, Hfr⟩
  have hwf := VsrWire.Cfg.cfgWF
  have hns : VsrWire.Cfg.cfgD.ns ≤ 255 := hwf.ns_le
  iunfold srvShare at Hsh
  icases Hsh with ⟨#Hprotos, #Hcps, #HsysI, #HregI, Hrep⟩
  ihave #Hd' := Hd
  iunfold vr_dist.deployRepr at Hd'
  icases Hd' with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  have hsl : i < VsrWire.Cfg.cfgD.servers.length := hi
  wp_auto
  wp_apply (wp_WellFormed v VsrWire.Cfg.cfgD) $$ []
  · iframe #
  rw [decide_eq_true hwf]
  wp_auto
  rw [decide_eq_false (show ¬ uint.Z v.Servers'.len ≤ uint.Z (W64 (i : Int)) by word)]
  wp_auto
  have hb : 0 ≤ sint.Z (W64 (i : Int)) ∧ sint.Z (W64 (i : Int)) < sint.Z v.Servers'.len := by
    constructor <;> word
  rw [ite_eq_left hb]
  obtain ⟨sa, hsa⟩ : ∃ sa, VsrWire.Cfg.cfgD.servers[i]? = some sa := ⟨_, List.getElem?_eq_getElem hsl⟩
  icases ownSlice_elem_acc (sint.Z (W64 (i : Int))) sa.val v.Servers' DFrac.discard
    (VsrWire.Cfg.cfgD.servers.map vr_dist.ServerAddrs.val) hb.1
    (by rw [show (sint.Z (W64 (i : Int))).toNat = i by word, List.getElem?_map, hsa]; rfl)
    $$ Hs with ⟨#Hsa, -⟩
  icases (ServerAddrs.ServerAddrs_access_load_Conf (GF := GF) _ sa.val DFrac.discard).access_strict $$ Hsa with ⟨Hf, -⟩
  wp_auto
  have hcfa : sa.conf ∈ VsrWire.Cfg.cfgD.cfgAddrs := by
    unfold vr_dist.Deployment.cfgAddrs
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? hsa))
  have hns' : v.Servers'.len = W64 (VsrWire.Cfg.cfgD.ns : Int) := by
    rw [show VsrWire.Cfg.cfgD.ns = VsrWire.Cfg.cfgD.servers.length from rfl]; word
  rw [hns']
  wp_apply (wp_waitConf γ sa.conf hcfa) $$ [] as %cf HP
  · iframe #
  iunfold confOk at HP
  icases HP with ⟨%n, %h, %r, %Hcf, #Hsize⟩
  obtain ⟨rfl, hconf⟩ := Hcf
  wp_apply (wp_runReplica γ i n h r hconf hi v) $$ [Hrep Hfr] as %hf
  · iframe; iframe #
  exact hf.elim

end proof

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
