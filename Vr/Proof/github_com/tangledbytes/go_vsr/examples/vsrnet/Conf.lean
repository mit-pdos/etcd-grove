/-
vr's configuration protocol (`vsrnet.go`: `Conf`, `heartbeatMs`, `requestMs`,
`choose`, `Conf.encode`, `decode`, `sendConf`, `Configure`, `awaitConf`, `waitConf`), ported from
dsverify-lab `examples/vr/proof/VsrProof/{Top/Orch,Top/AwaitConf,Wire/Basic}.lean` (notes/dsv-vr.md)
onto the net extension (`net.Dial`/`Listen`/`Listener.Accept`/`Conn.Write`/`Conn.Close` specs as
hypotheses, `GooseLang/Ext/Net/Proto.lean`'s laws) and Perennial's `io.ReadFull` (`io.wp_ReadFull`,
over an `io.readerOk` of the connection: Net's `net.conn_readerOk`, from `net.Conn.Read`'s spec).

* `VsrWire.Cfg.cfgD.cfgAddrs` (`DeployDefs.lean`): the configuration addresses, the clients', then
  the servers' (Go: `d.Clients[c].Conf`, `d.Servers[i].Conf`).
* `confBytes n h r`, `ConfOk ns n h r`: a configuration's three bytes; one `decode(b, ns)` accepts.
* `confProto γ`, `ackProto`, `confProtos γ`: the configuration's wire: what the orchestrator writes
  to a configuration address is a prefix of the bytes of one accepted configuration whose number
  of replicas is the system's (`fact γ (.size n)`); the answers mean nothing.
* `confOk γ cf`: what a machine learns, `cf` an accepted configuration with `fact γ (.size n)`.
* `Configure.wp_proof`: from `fact γ (.size n)` (the orchestrator's `ghost_size` of its
  `sizeTok`, as the lab's `wp_New_proof`), the configuration is sent to every client's and every
  server's configuration address (`deployRepr`).
* `waitConf.wp_proof`: what a machine receives at its configuration address is `confOk γ`.
-/
module

public import Net.Proof.net.AtAddr
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.Kit
public import Vr.Proof.github_com.tangledbytes.go_vsr.Wire.Addrs
public import Perennial.Proof.github_com.goose_lang.primitive.RandomUint64
public import Perennial.Proof.io.Link
public import Perennial.Golang.Theory.Chan.Idioms.Future
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.net.wire.Pkg
public import Net.Spec.net.Dial
public import Net.Spec.net.Listen
public import Net.Spec.net.Listener__Accept
public import Net.Spec.net.Conn__Read
public import Net.Spec.net.Conn__Write
public import Net.Spec.net.Conn__Close
public import GooseLang.Ext.Net.Stream
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.ConfDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open VsrModel VsrGhost

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The configuration's wire -/

section conf
variable [GooseExts]

end conf

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

end defs

/-! ## Pure facts -/

/-! ## The proofs -/

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
variable [π : NetProtoGS]
variable [vsrCfg : VsrWire.Cfg]

local notation "kpkg" => pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet

set_option goose.wp.extras true

theorem Configure.wp_proof (wp_Dial : net.Dial.spec (GF := GF) (hG := hG))
    (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_Read : net.Conn.Read.spec (GF := GF) (hG := hG)) :
    Configure.spec (GF := GF) (hG := hG) := by
  intro γ v n h r hc
  wp_start as ⟨#Hd, #Hps, #Hf⟩
  have hns := VsrWire.Cfg.cfgWF.ns_le
  have hn : n < 256 := by unfold ConfOk at hc; unfold vr_dist.maxServers at hns; omega
  have hh : h < 8 := hc.2.1
  have hr : r < 7 := hc.2.2
  wp_auto
  iunfold vr_dist.deployRepr at Hd
  icases Hd with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hls
  rw [List.length_map] at Hlc
  ihave #Hps' := Hps
  iunfold confProtos at Hps'
  -- the clients
  ihave HI : (∃ (k : Nat) (mv : github_com.tangledbytes.go_vsr.examples.vsrnet.ClientAddrs),
      "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗
      "%Hk" ∷ ⌜k ≤ VsrWire.Cfg.cfgD.clients.length⌝ : IProp GF)
    $$ [i c]
  · iexists 0, _
    iframe
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < VsrWire.Cfg.cfgD.clients.length := by word
    have hcl : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hcl, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, VsrWire.Cfg.cfgD.clients[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int)))
      (VsrWire.Cfg.cfgD.clients.map vr_dist.ClientAddrs.val) DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    have ha : VsrWire.Cfg.cfgD.cfgAddrs[k]? = some mm.conf := by
      unfold vr_dist.Deployment.cfgAddrs
      rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map, hmm]; rfl
    ihave #Hpa := (BigSepL.bigSepL_lookup (PROP := IProp GF)
      (Φ := fun _ a => addrProto (Gg := hG.goose_globalGS) a (confProto γ) ackProto) ha) $$ Hps'
    wp_for
    wp_method_call
    wp_auto
    wp_apply Conf.encode.wp_proof n h r hn hh hr as %bsl Hbsl
    wp_apply sendConf.wp_proof wp_Dial wp_Write wp_Close wp_Read γ mm.conf bsl n h r hc
      $$ [$Hpa $Hf $Hbsl] as %ok -
    cases ok
    · simp only [Bool.not_false]
      cleanup_bool_decide
      wp_auto
      wp_apply time.wp_Sleep
      wp_for_post
      iframe
    · simp only [Bool.not_true]
      cleanup_bool_decide
      wp_for_post
      have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
      rw [hwk]
      iframe
      iexists (k + 1), _
      iframe
      ipureintro
      exact hk
  · have hkl : k = VsrWire.Cfg.cfgD.clients.length := by word
    subst hkl
    -- the servers
    ihave HI : (∃ (k : Nat) (mv : github_com.tangledbytes.go_vsr.examples.vsrnet.ServerAddrs),
        "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ mv ∗
        "%Hk" ∷ ⌜k ≤ VsrWire.Cfg.cfgD.servers.length⌝ : IProp GF)
      $$ [i s]
    · iexists 0, _
      iframe
      ipureintro
      omega
    wp_for HI
    wp_if_destruct
    · have hk : k < VsrWire.Cfg.cfgD.servers.length := by word
      have hcl : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by word
      have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
      simp only [h0, hcl, and_self, ↓reduceIte]
      have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
      obtain ⟨mm, hmm⟩ : ∃ mm, VsrWire.Cfg.cfgD.servers[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
      wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int)))
        (VsrWire.Cfg.cfgD.servers.map vr_dist.ServerAddrs.val) DFrac.discard mm.val h0) $$ [] as -
      · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
      have ha : VsrWire.Cfg.cfgD.cfgAddrs[VsrWire.Cfg.cfgD.clients.length + k]? = some mm.conf := by
        unfold vr_dist.Deployment.cfgAddrs
        rw [List.getElem?_append_right (by simp), List.getElem?_map]
        simp [hmm]
      ihave #Hpa := (BigSepL.bigSepL_lookup (PROP := IProp GF)
        (Φ := fun _ a => addrProto (Gg := hG.goose_globalGS) a (confProto γ) ackProto) ha) $$ Hps'
      wp_for
      wp_method_call
      wp_auto
      wp_apply Conf.encode.wp_proof n h r hn hh hr as %bsl Hbsl
      wp_apply sendConf.wp_proof wp_Dial wp_Write wp_Close wp_Read γ mm.conf bsl n h r hc
        $$ [$Hpa $Hf $Hbsl] as %ok -
      cases ok
      · simp only [Bool.not_false]
        cleanup_bool_decide
        wp_auto
        wp_apply time.wp_Sleep
        wp_for_post
        iframe
      · simp only [Bool.not_true]
        cleanup_bool_decide
        wp_for_post
        have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
          rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
        rw [hwk]
        iframe
        iexists (k + 1), _
        iframe
        ipureintro
        exact hk
    · iapply HΦ
      itrivial

theorem waitConf.wp_proof (wp_Listen : net.Listen.spec (GF := GF) (hG := hG))
    (wp_Accept : net.Listener.Accept.spec (GF := GF) (hG := hG))
    (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_Read : net.Conn.Read.spec (GF := GF) (hG := hG)) :
    waitConf.spec (GF := GF) (hG := hG) := by
  intro γ addr hm
  wp_start as #Hps
  obtain ⟨i, hca⟩ := List.mem_iff_getElem?.1 hm
  ihave #Hps' := Hps
  iunfold confProtos at Hps'
  ihave #Hpa := (BigSepL.bigSepL_lookup (PROP := IProp GF)
    (Φ := fun _ a => addrProto (Gg := hG.goose_globalGS) a (confProto γ) ackProto) hca) $$ Hps'
  wp_auto
  wp_apply chan.wp_make2 (V := Conf) (W64 1) $$ [] as %ch %γch ⟨#Hch, -, Hoc⟩
  · ipureintro; decide
  iapply fupd_wp
  imod start_future (V := Conf) ch γch _ (.inr rfl) $$ Hch Hoc with ⟨%γf, #Hfut, HAwait⟩
  imod future_alloc_promise (V := Conf) γf ch (confOk (G := hG.goose_globalGS) γ) [] $$ Hfut HAwait
    with ⟨Hful, HAwait⟩
  imodintro
  wp_apply wp_fork $$ [Hful]
  · wp_apply (awaitConf.wp_proof wp_Listen wp_Accept wp_Write wp_Close wp_Read γ γf ch addr)
      $$ [Hful]
    · iframe; iframe #
    itrivial
  wp_apply (wp_future_await (t := Conf.ty) γf ch _) $$ [HAwait]
    as %cf %P %pre %post ⟨%Hsplit, HP, -⟩
  · iframe; iframe #
  have hP : P = confOk (G := hG.goose_globalGS) γ := by
    rcases pre with _ | ⟨_, pre⟩
    · simp only [List.nil_append, List.cons.injEq] at Hsplit; exact Hsplit.1.symm
    · simp at Hsplit
  subst hP
  iapply HΦ
  iframe

end proof

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
