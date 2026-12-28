/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Etcd__Close.lean` (the early form): with no server and no error channel, `Close` closes `stopc`, ranges over closed channels, and
closes the listeners. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__Close
public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__GetLogger
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getAdvertisePeerURLs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getAdvertiseClientURLs
public import Spec.go_etcd_io.etcd.server.v3.verify.MustVerifyIfEnabled
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Sync
public import Spec.go_uber_org.zap.Strings
public import Spec.go_uber_org.zap.String
public import Spec.context.WithTimeoutBackground
public import Proof.go_etcd_io.etcd.server.v3.embed.StartRange
public import Perennial.Spec.sync.Once__Do

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener serveCtx)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_logger
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_loggerMu

/-- A receive from `serversC`, once closed and empty: nothing. -/
private theorem noServers_recv (γ : ChanNames) (Φ : Loc → Bool → IProp GF) :
    embed.isNoServers γ ∗ Φ null false ⊢ recvAu γ Loc Φ := by
  unfold embed.isNoServers recvAu
  iintro ⟨#Hinv, HΦ⟩
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists _
  iframe Hi
  dsimp only
  iintro Hi
  imod Hmask with -
  imod Hclose $$ [Hi] with -
  · inext; iexact Hi
  imodintro
  iexact HΦ

/-- What `Close` reads of a peer listener: its `close`, if it is not nil, may be called. -/
private theorem peer_close (Lp : GoInterface → IProp GF) (p : Loc) :
    embed.ownPeerListener Lp p ⊢ |={⊤}=> □ ∃ cl : GoFunc, (structFieldRef peerListener go!"close" p) ↦□ cl ∗ embed.closeFnOk cl := by
  unfold embed.ownPeerListener
  iintro ⟨%l, %cl, -, -, Hc, -, -, #Hf⟩
  simp only [named]
  ipersist Hc
  imodintro
  imodintro
  iexists cl
  iframe #

private theorem peers_close (Lp : GoInterface → IProp GF) (ps : List Loc) :
    ([∗list] p ∈ ps, embed.ownPeerListener Lp p) ⊢ |={⊤}=> □ [∗list] p ∈ ps, ∃ cl : GoFunc, (structFieldRef peerListener go!"close" p) ↦□ cl ∗ embed.closeFnOk cl := by
  induction ps with
  | nil => iintro -; imodintro; imodintro; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons p ps ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H2⟩
    imod peer_close Lp p $$ H1 with #H1
    imod ih $$ H2 with #H2
    imodintro; imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe #

set_option maxHeartbeats 4000000 in
theorem embed.Etcd.Close.wp_proofEarly (Lp : GoInterface → IProp GF)
    (wp_GetLogger : embed.Etcd.GetLogger.specSlot (GF := GF) (hG := hG))
    (wp_advertisePeer : embed.Config.getAdvertisePeerURLs.spec (GF := GF) (hG := hG))
    (wp_advertiseClient : embed.Config.getAdvertiseClientURLs.spec (GF := GF) (hG := hG))
    (wp_MustVerify : srvverify.MustVerifyIfEnabled.specUnset (GF := GF) (hG := hG))
    (wp_Sync : zap.Logger.Sync.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_WithTimeout : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_Do : sync.Once.Do.spec (GF := GF) (hG := hG)) :
    embed.Etcd.Close.specEarly (GF := GF) (hG := hG) Lp := by
  intro e c us u
  wp_start as ⟨%Hoff, He⟩
  iunfold embed.ownEtcdEarly at He
  iNamed He
  icases Estop with ⟨%stopc, %γs, Estop, Hstop⟩
  icases Epeers with ⟨%n, %peers, Epeers, Hpeers⟩
  icases Eclients with ⟨%clients, %ls, Eclients, Hcl, #Hcls⟩
  icases Esctxs with ⟨%sctxs, Esctxs, Hm⟩
  iunfold embed.ownPeerListeners at Hpeers
  iNamed Hpeers
  ihave #Hr := Erefs
  iunfold embed.isCfgRefs at Hr
  iNamed Hr
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iapply fupd_wp
  imod peers_close Lp ps $$ Hls with #Hpc
  imod sync.init_Once _ (ownBroadcastChan stopc γs iprop(True) .Pending) iprop(True) (E := ⊤) $$ [$Eonce $Hstop] with #Honce
  ipersist Epeers
  ipersist Eclients
  ipersist Hcl
  ipersist Emetrics
  ipersist Esctxs
  ipersist Eserver
  ipersist Eerrc
  ipersist Etracing
  ipersist Estop
  imodintro
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_String _ _ $$ [] as %f1 -
  try wp_auto
  wp_apply wp_String _ _ $$ [] as %f2 -
  try wp_auto
  wp_apply wp_advertisePeer _ _ DFrac.discard c us.advertisePeer Rplain.advertisePeer $$ [Ecfg] as %o1 ⟨Ecfg, -, -⟩
  · iframe Ecfg; iexact RadvertisePeer
  try wp_auto
  wp_apply wp_Strings _ _ $$ [] as %f3 -
  try wp_auto
  wp_apply wp_advertiseClient _ _ DFrac.discard c us.advertiseClient Rplain.advertiseClient $$ [Ecfg] as %o2 ⟨Ecfg, -, -⟩
  · iframe Ecfg; iexact RadvertiseClient
  try wp_auto
  wp_apply wp_Strings _ _ $$ [] as %f4 -
  try wp_auto
  wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1, f2, f3, f4]
  isplitr
  · ipureintro; rfl
  iintro %sl1 -
  try wp_auto
  wp_apply wp_GetLogger e _ c $$ [Ecfg Emu] as ⟨Ecfg, Emu⟩
  · iframe Ecfg Emu
  try wp_auto
  wp_apply wp_Info c.logger' _ _ $$ []
  · iframe #
  try wp_auto
  ipersist e
  wp_apply wp_Do _ (ownBroadcastChan stopc γs iprop(True) .Pending) iprop(True) _ $$ []
  · iframe Honce
    iintro %Ψ !> Ho HΨ
    wp_auto
    wp_apply wp_broadcast_chan_close stopc γs iprop(True) $$ [Ho] as -
    · iframe Ho; imodintro; itrivial
    try wp_auto
    iapply HΨ
    itrivial
  try wp_auto
  wp_func_lits
  ipersist timeout
  ipersist lg
  ipersist fields
  -- no server was started: each `serversC` is closed and empty
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply embed.range_closed iprop(∃ v : Loc, sctx_ptr ↦ v) _ u sctxs _ ?_ $$ [$Hm sctx HΦ defer Ecfg]
  rotate_left
  · isplitl [sctx]
    · iexists _; iexact sctx
    iintro ⟨Hm, -⟩
    try wp_auto
    wp_func_lits
    -- the contexts' `cancel`
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    iapply embed.range_closed iprop(∃ v : Loc, sctx_ptr ↦ v) _ u sctxs _ ?_ $$ [$Hm sctx HΦ defer Ecfg]
    rotate_left
    · isplitl [sctx]
      · iexists _; iexact sctx
      iintro ⟨Hm, -⟩
      try wp_auto
      -- the client listeners
      rename_i iu_ptr
      irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
      ihave %Hlen := ownSlice_len _ _ _ $$ Hcl
      ihave HF : (∃ (k iv : w64), "i" ∷ i_ptr ↦ k ∗ "Hiu" ∷ iu_ptr ↦ iv ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z clients.len⌝ : IProp GF) $$ [i Hiu]
      · iexists W64 0, _
        iframe
        ipureintro
        exact ⟨by decide, Hlen.2⟩
      wp_for HF
      obtain ⟨Hk1, Hk2⟩ := Hk
      (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
      wp_if_destruct
      · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z clients.len := ⟨Hk1, Hif⟩
        simp only [Hb, _root_.and_self, ↓reduceIte]
        list_elem ls (sint.nat k) as l
        wp_apply (wp_load_slice_index clients (sint.Z k) ls DFrac.discard l Hk1) $$ [] as -
        · iframe #; ipureintro; exact Hl_lookup
        try wp_auto
        icases BigSepL.bigSepL_lookup (Φ := fun _ (l : GoInterface) => lisClosable l) Hl_lookup $$ Hcls with #Hl
        iunfold lisClosable at Hl
        icases Hl with ⟨%ii, %hii, #Hl⟩
        iunfold lisSharedOk at Hl
        icases Hl with ⟨#Hclose, -⟩
        iunfold errMethodOk at Hclose
        subst hii
        simp only [Hb, _root_.and_self, ↓reduceIte]
        wp_apply (wp_load_slice_index clients (sint.Z k) ls DFrac.discard _ Hk1) $$ [] as -
        · iframe #; ipureintro; exact Hl_lookup
        try wp_auto
        simp only [Hb, _root_.and_self, ↓reduceIte]
        wp_apply (wp_load_slice_index clients (sint.Z k) ls DFrac.discard _ Hk1) $$ [] as -
        · iframe #; ipureintro; exact Hl_lookup
        try wp_auto
        wp_apply Hclose as %cerr -
        try wp_auto
        wp_for_post
        iframe Hm HΦ defer Ecfg
        iexists k + W64 1, k
        iframe
        ipureintro
        constructor <;> word
      (try wp_auto)
      -- no metrics listener
      ihave HF : (∃ k : w64, "i" ∷ i_ptr ↦ k ∗ "%Hk" ∷ ⌜k = W64 0⌝ : IProp GF) $$ [i]
      · iexists W64 0
        iframe
        ipureintro; rfl
      wp_for HF
      subst Hk
      (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
      wp_if_destruct
      · exfalso; revert Hif; decide
      try wp_auto
      -- the peer listeners that opened
      rename_i iv_ptr
      irename : (iv_ptr ↦ zero_val w64 : IProp GF) => Hiv
      ihave %Hplen := ownSlice_len _ _ _ $$ Hps
      ihave HF : (∃ (k iv : w64), "i" ∷ i_ptr ↦ k ∗ "Hiv" ∷ iv_ptr ↦ iv ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z peers.len⌝ : IProp GF) $$ [i Hiv]
      · iexists W64 0, _
        iframe
        ipureintro
        exact ⟨by decide, Hplen.2⟩
      wp_for HF
      obtain ⟨Hk3, Hk4⟩ := Hk
      (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
      wp_if_destruct
      · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z peers.len := ⟨Hk3, by assumption⟩
        simp only [Hb, _root_.and_self, ↓reduceIte]
        list_elem ps (sint.nat k) as p
        wp_apply (wp_load_slice_index peers (sint.Z k) ps DFrac.discard p Hk3) $$ [] as -
        · iframe #; ipureintro; exact Hp_lookup
        try wp_auto
        icases BigSepL.bigSepL_lookup (Φ := fun _ (p : Loc) => iprop(∃ cl : GoFunc, (structFieldRef peerListener go!"close" p) ↦□ cl ∗ embed.closeFnOk cl))
          Hp_lookup $$ Hpc with ⟨%cl, #Hclf, #Hclok⟩
        simp only [Hb, _root_.and_self, ↓reduceIte]
        wp_apply (wp_load_slice_index peers (sint.Z k) ps DFrac.discard p Hk3) $$ [] as -
        · iframe #; ipureintro; exact Hp_lookup
        try wp_auto
        cases hp : decide (p = null)
        rotate_left
        · -- a nil entry: skipped
          try wp_auto
          wp_for_post
          iframe Hm HΦ defer Ecfg
          iexists k + W64 1, k
          iframe
          ipureintro
          constructor <;> word
        wp_auto
        simp only [Hb, _root_.and_self, ↓reduceIte]
        wp_apply (wp_load_slice_index peers (sint.Z k) ps DFrac.discard p Hk3) $$ [] as -
        · iframe #; ipureintro; exact Hp_lookup
        try wp_auto
        cases hcl : decide (cl = func.nil)
        rotate_left
        · -- no `close`: skipped
          try wp_auto
          wp_for_post
          iframe Hm HΦ defer Ecfg
          iexists k + W64 1, k
          iframe
          ipureintro
          constructor <;> word
        try wp_auto
        wp_apply context.wp_Background
        try wp_auto
        wp_apply wp_WithTimeout _ $$ [] as %cctx %ccd %ccancel ⟨#Hccancel, -, -⟩
        · iapply context.isClosedchanInit_of_init $$ Pctx
        try wp_auto
        simp only [Hb, _root_.and_self, ↓reduceIte]
        wp_apply (wp_load_slice_index peers (sint.Z k) ps DFrac.discard p Hk3) $$ [] as -
        · iframe #; ipureintro; exact Hp_lookup
        try wp_auto
        iunfold embed.closeFnOk at Hclok
        wp_apply Hclok as %cerr -
        try wp_auto
        wp_apply Hccancel
        try wp_auto
        wp_for_post
        iframe Hm HΦ defer Ecfg
        iexists k + W64 1, k
        iframe
        ipureintro
        constructor <;> word
      try wp_auto
      -- the deferred function
      wp_apply wp_Info c.logger' _ _ $$ []
      · iframe #
      try wp_auto
      wp_apply wp_MustVerify _ $$ []
      · ipureintro; exact Hoff
      try wp_auto
      wp_apply wp_Sync c.logger' $$ []
      · iexact Elg
      try wp_auto
      iapply HΦ
      itrivial
    · intro k sc
      iintro ⟨#Hc, ⟨%v, sctx⟩⟩
      ihave #Hc1 := Hc
      iunfold embed.isClosedCtx at Hc1
      icases Hc1 with ⟨%lg, %ch, %γ, #Hb, #Hno⟩
      iunfold embed.isServeCtxBase at Hb
      iNamed Hb
      icases Scancel with ⟨%cancel, #Hcf, #Hcok⟩
      wp_auto
      iunfold embed.cancelOk at Hcok
      wp_apply Hcok
      try wp_auto
      isplitr
      · ipureintro; rfl
      iexists _; iexact sctx
  · intro k sc
    iintro ⟨#Hc, ⟨%v, sctx⟩⟩
    ihave #Hc1 := Hc
    iunfold embed.isClosedCtx at Hc1
    icases Hc1 with ⟨%lg, %ch, %γ, #Hb, #Hno⟩
    iunfold embed.isServeCtxBase at Hb
    iNamed Hb
    wp_auto
    ihave HF : (∃ v0 : Loc, "ss" ∷ ss_ptr ↦ v0 : IProp GF) $$ [ss]
    · iexists _; iexact ss
    wp_for HF
    try wp_auto
    wp_bind (App (Val (chan.receive _)) _)
    iapply chan.wp_receive (V := Loc) ch γ $$ Schan
    iintro -
    iapply noServers_recv γ
    iframe Hno
    try wp_auto
    wp_for_post
    try wp_auto
    isplitr
    · ipureintro; rfl
    iexists _; iexact sctx

end proof

end EtcdGrove
end Perennial
