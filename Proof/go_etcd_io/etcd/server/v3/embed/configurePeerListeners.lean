/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/configurePeerListeners.lean`. Lean-first, no Rocq counterpart.

The network's ghost names are the address's (`http.httpProtoAtG` hides them), so `NewListenerWithOpts`'s spec is taken for all of them. The listener's
`close` reads the result variable `peers`, which the function writes as it returns: its contract is shown after that write.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.configurePeerListeners
public import Spec.go_etcd_io.etcd.server.v3.embed.updateCipherSuites
public import Spec.go_etcd_io.etcd.server.v3.embed.updateMinMaxVersions
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.NewListenerWithOpts
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.WithSocketOpts
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.WithTLSInfo
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.WithTimeout
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo__Empty
public import Spec.net.url.URL__String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.String
public import Proof.go_etcd_io.etcd.server.v3.embed.StartDeferLaw

@[expose] public section

set_option maxRecDepth 100000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.configurePeerListeners.wp_proof
    (wp_SelfCert : embed.Config.PeerSelfCert.law (GF := GF) (hG := hG))
    (wp_updateCipherSuites : embed.updateCipherSuites.spec (GF := GF) (hG := hG))
    (wp_updateVersions : embed.updateMinMaxVersions.spec (GF := GF) (hG := hG))
    (wp_Empty : transport.TLSInfo.Empty.spec (GF := GF) (hG := hG))
    (wp_NewListener : ∀ π : NetProtoGS, transport.NewListenerWithOpts.spec (GF := GF) (hG := hG) (π := π))
    (wp_WithTLSInfo : transport.WithTLSInfo.spec (GF := GF) (hG := hG))
    (wp_WithSocketOpts : transport.WithSocketOpts.spec (GF := GF) (hG := hG))
    (wp_WithTimeout : transport.WithTimeout.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_LoggerError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (wp_URLString : http.URLStringPlain_spec (GF := GF) (hG := hG))
    (wp_zapError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG)) :
    embed.configurePeerListeners.spec (GF := GF) (hG := hG) := by
  intro pa Pp p c vn vx lus hvn hvx hcs hauto htls hso0 hbind
  wp_start as ⟨#Hover, Hc, #Hlg, #Hus, #Hap⟩
  iunfold embed.peerAp at Hap
  icases Hap with ⟨⟨%u, %hlus⟩, #Hproto⟩
  obtain ⟨rfl, rfl⟩ := hlus
  have hu := hbind u (List.mem_singleton.2 rfl)
  iunfold http.httpProtoAtG at Hproto
  icases Hproto with ⟨%hP, %hX, %π, #Haddr⟩
  -- the timeouts: rafthttp's variables, read-only once the start is over
  ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
  · ihave #Hrpk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
    · iPkgInit
    iapply isPkgInit_access $$ Hrpk
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HCRT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HCWT, -⟩
  iapply fupd_wp
  imod (startCell_over ⊤ CoPset.subseteq_top _ _) $$ Hover HCRT with #HCRTr
  imod (startCell_over ⊤ CoPset.subseteq_top _ _) $$ Hover HCWT with #HCWTr
  imodintro
  wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  have acc : ∀ t' : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo, (p ↦ c : IProp GF) ⊢
      structFieldRef Config go!"PeerTLSInfo" p ↦ c.PeerTLSInfo' ∗
        (structFieldRef Config go!"PeerTLSInfo" p ↦ t' -∗ p ↦ { c with PeerTLSInfo' := t' }) := fun t' => Access.access
  have acc0 : (p ↦ c : IProp GF) ⊢ structFieldRef Config go!"PeerTLSInfo" p ↦ c.PeerTLSInfo' ∗
      (structFieldRef Config go!"PeerTLSInfo" p ↦ c.PeerTLSInfo' -∗ p ↦ c) := acc c.PeerTLSInfo'
  have acc1 : (p ↦ c : IProp GF) ⊢ structFieldRef Config go!"PeerTLSInfo" p ↦ c.PeerTLSInfo' ∗
      (structFieldRef Config go!"PeerTLSInfo" p ↦ { c.PeerTLSInfo' with MinVersion' := vn, MaxVersion' := vx } -∗
        p ↦ embed.peerVersions c vn vx) := acc _
  icases acc0 $$ Hc with ⟨Ht, Hback⟩
  wp_apply wp_updateCipherSuites _ _ _ hcs $$ [Ht] as Ht
  · iexact Ht
  ihave Hc := Hback $$ Ht
  try wp_auto
  wp_apply wp_SelfCert p _ hauto $$ [Hc] as Hc
  · iexact Hc
  try wp_auto
  icases acc1 $$ Hc with ⟨Ht, Hback⟩
  wp_apply wp_updateVersions _ _ _ _ vn vx hvn hvx $$ [Ht] as Ht
  · iframe Ht
  ihave Hc := Hback $$ Ht
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = embed.peerVersions c vn vx := ⟨_, rfl⟩
  have h2 : c1.PeerTLSInfo'.CertFile' = go!"" ∧ c1.PeerTLSInfo'.KeyFile' = go!"" := by rw [hc1]; exact htls
  have h3 : c1.ListenPeerUrls' = c.ListenPeerUrls' := by rw [hc1]; rfl
  have h4 : c1.logger' = c.logger' := by rw [hc1]; rfl
  have h8 : c1.SocketOpts'.ReusePort' = false ∧ c1.SocketOpts'.ReuseAddress' = false := by rw [hc1]; exact hso0
  rw [← hc1, ← h3, ← h4]
  clear hc1 acc acc0 acc1
  ihave %hul := ownSlice_len _ _ _ $$ Hus
  have hul1 : sint.Z c1.ListenPeerUrls'.len = 1 := by
    have h1 := hul.1; have h2 := hul.2; simp only [List.length_singleton] at h1; word
  try wp_auto
  wp_apply wp_Empty as %b %hb
  obtain rfl : b = true := hb.2 htls
  try wp_auto
  wp_apply (wp_slice_make2 (V := Loc)) $$ [] as %sl ⟨Hsl, -⟩
  · ipureintro; rw [hul1]; decide
  rw [show List.replicate (sint.nat c1.ListenPeerUrls'.len) (zero_val Loc) = [null] by
    rw [show sint.nat c1.ListenPeerUrls'.len = 1 by word]; rfl]
  ihave %hsl := ownSlice_len _ _ _ $$ Hsl
  have hsl1 : sint.Z sl.len = 1 := by
    have h1 := hsl.1; have h2 := hsl.2; simp only [List.length_singleton] at h1; word
  try wp_auto
  -- the loop: one URL
  have hs1 : ¬ u.Scheme' = go!"https" := by rw [hu.1.1]; decide
  have hs2 : ¬ u.Scheme' = go!"unixs" := by rw [hu.1.1]; decide
  have hs3 : ¬ u.Scheme' = go!"unix" := by rw [hu.1.1]; decide
  ihave HF : (∃ (k : w64), "ik" ∷ i_ptr ↦ k ∗ "Hc" ∷ p ↦ c1 ∗ "cfg" ∷ cfg_ptr ↦ p ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗ "peers" ∷ peers_ptr ↦ sl ∗
      "Hm" ∷ ((⌜k = W64 0⌝ ∗ sl ↦* [null]) ∨
        (⌜k = W64 1⌝ ∗ ∃ (pl ip : Loc) (l : GoInterface) (f : GoFunc), sl ↦* [pl] ∗ ip ↦ W64 0 ∗ (structFieldRef peerListener go!"Listener" pl) ↦ l ∗
          (structFieldRef peerListener go!"serve" pl) ↦ (zeroValDef : GoFunc) ∗ (structFieldRef peerListener go!"close" pl) ↦ f ∗
          embed.peerLis u.Host' Pp l ∗ lisClosable l ∗ (peers_ptr ↦□ sl -∗ sl ↦*□ [pl] -∗ ip ↦□ W64 0 -∗
            (structFieldRef peerListener go!"Listener" pl) ↦□ l -∗ embed.closeFnOk f))) : IProp GF)
    $$ [i Hc cfg err peers Hsl]
  · iexists W64 0; iframe i Hc cfg err peers
    ileft; iframe; ipureintro; rfl
  wp_for HF
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  icases Hm with (⟨%hk, Hsl⟩ | ⟨%hk, Hm⟩)
  · subst hk
    rw [decide_eq_true (show sint.Z (W64 0) < sint.Z c1.ListenPeerUrls'.len by rw [hul1]; decide)]
    simp only [↓reduceIte]
    wp_auto
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z c1.ListenPeerUrls'.len from ⟨by decide, by rw [hul1]; decide⟩, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index c1.ListenPeerUrls' (sint.Z (W64 0)) [u] _ u (by decide)) $$ [] as -
    · iframe Hus; ipureintro; rfl
    rw [decide_eq_true hu.1.1]
    wp_auto
    wp_apply wp_Empty as %b2 %hb2
    obtain rfl : b2 = true := hb2.2 h2
    wp_auto
    wp_bind (If _ _ _)
    iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ p ↦ c1 ∗ cfg_ptr ↦ p ∗ u_ptr ↦ u)) $$ [Hc cfg u]
    · rcases hca : c1.PeerTLSInfo'.ClientCertAuth' with _ | _
      · wp_auto
        iframe; ipureintro; rfl
      · wp_auto
        wp_apply (wp_URLString _ _ _ hu.1) $$ [u] as u
        · first | iexact u | (iframe; iPkgInit)
        wp_apply wp_String as %f -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨-, -⟩
        wp_auto
        wp_apply wp_Warn $$ []
        · iframe Hlg
        iframe; ipureintro; rfl
    iintro %w ⟨%hw, Hc, cfg, u⟩
    subst hw
    wp_auto
    wp_func_lits
    wp_auto
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len from ⟨by decide, by rw [hsl1]; decide⟩, _root_.and_self, ↓reduceIte]
    wp_apply (wp_store_slice_index (V := Loc) sl (sint.Z (W64 0)) [null]) $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; decide
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len from ⟨by decide, by rw [hsl1]; decide⟩, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (V := Loc) sl (sint.Z (W64 0)) [«$r0_ptr»] _ «$r0_ptr» (by decide)) $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; rfl
    wp_auto
    wp_apply wp_WithTLSInfo as %f1 #Hf1
    wp_apply wp_WithSocketOpts as %f2 #Hf2
    wp_apply wp_WithTimeout as %f3 #Hf3
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %os ⟨Hos, -⟩
    wp_auto
    rw [show (([f1, zero_val GoFunc, zero_val GoFunc].set (sint.nat (W64 (0 + 1))) f2).set (sint.nat (W64 (0 + 1 + 1))) f3) = [f1, f2, f3] from rfl]
    icases (typedPointsto_half_split p c1 1).1 $$ Hc with ⟨Hc1, Hc2⟩
    have accS : (p ↦{DFrac.own (1 : Qp).half} c1 : IProp GF) ⊢ structFieldRef Config go!"SocketOpts" p ↦{DFrac.own (1 : Qp).half} c1.SocketOpts' ∗
      (structFieldRef Config go!"SocketOpts" p ↦{DFrac.own (1 : Qp).half} c1.SocketOpts' -∗ p ↦{DFrac.own (1 : Qp).half} c1) := Access.access
    have accT : (p ↦{DFrac.own (1 : Qp).half} c1 : IProp GF) ⊢ structFieldRef Config go!"PeerTLSInfo" p ↦{DFrac.own (1 : Qp).half} c1.PeerTLSInfo' ∗
      (structFieldRef Config go!"PeerTLSInfo" p ↦{DFrac.own (1 : Qp).half} c1.PeerTLSInfo' -∗ p ↦{DFrac.own (1 : Qp).half} c1) := Access.access
    icases accS $$ Hc1 with ⟨Hso, Hback1⟩
    icases accT $$ Hc2 with ⟨Hti, Hback2⟩
    ihave %hsn := typedPointsto_not_null $$ Hso
    ihave %htn := typedPointsto_not_null $$ Hti
    obtain ⟨us, hus⟩ : ∃ us : List (go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions → go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions), us =
      [fun v => { v with tlsInfo' := structFieldRef Config go!"PeerTLSInfo" p }, fun v => { v with socketOpts' := structFieldRef Config go!"SocketOpts" p },
        fun v => { v with writeTimeout' := W64 5000000000, readTimeout' := W64 5000000000 }] := ⟨_, rfl⟩
    have hso : (transport.optsOf us).socketOpts' = structFieldRef Config go!"SocketOpts" p := by rw [hus]; rfl
    have hti : (transport.optsOf us).tlsInfo' = structFieldRef Config go!"PeerTLSInfo" p := by rw [hus]; rfl
    ihave #Hap := lisAddrProto_of_addrProto u.Host' (http.httpCliP Pp) (http.httpSrvP Pp) $$ Haddr
    wp_apply wp_NewListener π u.Scheme' _ _ [f1, f2, f3] us
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) c1.SocketOpts' c1.PeerTLSInfo' u.Host' _ _ hs3 hs2 hs1 h8 (by rw [hus]; exact Or.inr rfl)
      $$ [Hos Hso Hti] as %l %err ⟨-, Hso, Hti, Hl⟩
    · iframe Hap Hos
      isplitr
      · rw [hus]
        iapply BigSepL2.bigSepL2_cons.2
        iframe Hf1
        iapply BigSepL2.bigSepL2_cons.2
        iframe Hf2
        iapply BigSepL2.bigSepL2_cons.2
        iframe Hf3
        iapply BigSepL2.bigSepL2_nil.2
        iempintro
      unfold transport.soptsAt transport.tlsAt
      rw [hso, hti]
      isplitl [Hso]
      · iright; iexact Hso
      iright; iexact Hti
    iunfold transport.soptsAt at Hso
    iunfold transport.tlsAt at Hti
    rw [hso, hti]
    icases Hso with (%hbad | Hso)
    · exact absurd hbad hsn
    icases Hti with (%hbad | Hti)
    · exact absurd hbad htn
    ihave Hc1 := Hback1 $$ Hso
    ihave Hc2 := Hback2 $$ Hti
    ihave Hc := (typedPointsto_half_split p c1 1).2 $$ [Hc1 Hc2]
    · iframe
    icases Hl with (⟨%he, Hl⟩ | ⟨%hl, -, #He⟩)
    rotate_left
    · -- the listen fails
      ihave %hne := errReadable_ne _ $$ He
      cases err with
      | nil => exact absurd rfl hne
      | ok ei =>
        wp_auto
        wp_apply wp_zapError _ $$ [] as %f -
        (try wp_auto)
        wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f]
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨-, -⟩
        wp_auto
        wp_apply wp_LoggerError $$ []
        · iframe Hlg
        wp_for_post
        -- the deferred loop is over the nil result
        ihave HF : ("ik" ∷ i_ptr ↦ W64 0 : IProp GF) $$ [i]
        · iexact i
        wp_for HF
        iapply HΦ
        iframe Hc
        iright
        iframe He
        ipureintro; rfl
    subst he
    wp_auto
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len from ⟨by decide, by rw [hsl1]; decide⟩, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (V := Loc) sl (sint.Z (W64 0)) [«$r0_ptr»] _ «$r0_ptr» (by decide)) $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; rfl
    wp_for_post
    icases lisServe_closable l _ $$ Hl with ⟨Hl, #Hlc⟩
    iStructNamed «$r0»
    iframe HΦ defer
    iexists W64 0 + W64 1
    iframe ik Hc cfg err peers
    iright
    isplitr
    · ipureintro; decide
    iexists _, _, l, _
    iframe Hsl i Listener serve close Hlc
    isplitl [Hl]
    · unfold embed.peerLis
      isplitr
      · ipureintro; exact hP
      iexists hX, π
      iframe Haddr Hl
    iintro #Hpv #Hslv #Hiv #Hlv
    unfold embed.closeFnOk
    iintro !> %ctx !> %Φ' - HΦ'
    wp_auto
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len from ⟨by decide, by rw [hsl1]; decide⟩, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (V := Loc) sl (sint.Z (W64 0)) [«$r0_ptr»] _ «$r0_ptr» (by decide)) $$ [] as -
    · iframe Hslv; ipureintro; rfl
    iunfold lisClosable at Hlc
    icases Hlc with ⟨%ii, %hii, #Hlc⟩
    subst hii
    iunfold lisSharedOk at Hlc
    icases Hlc with ⟨#Hcl, -⟩
    iunfold errMethodOk at Hcl
    wp_auto
    wp_apply Hcl as %cerr -
    (try wp_auto)
    iapply HΦ'
    itrivial
  subst hk
  rw [decide_eq_false (show ¬ sint.Z (W64 1) < sint.Z c1.ListenPeerUrls'.len by rw [hul1]; decide)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hm with ⟨%pl, %ip, %l, %f, Hsl, Hip, Hl, Hserve, Hclose, HL, #Hlc, Hf⟩
  iapply wp_fupd
  wp_auto
  ipersist peers
  ipersist Hsl
  ipersist Hip
  ipersist Hl
  imodintro
  (try wp_auto)
  ihave #Hf : embed.closeFnOk f $$ [Hf]
  · iapply Hf $$ peers Hsl Hip Hl
  iapply HΦ
  iframe Hc
  ileft
  isplitr
  · ipureintro; rfl
  iunfold embed.ownPeerListeners
  iexists [pl]
  simp only [named]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  iapply BigSepL.bigSepL_singleton.2
  unfold embed.ownPeerListener
  simp only [named]
  iexists l, f
  iframe Hl Hserve Hclose HL Hlc Hf

end proof

end EtcdGrove
end Perennial
