# First decode of a probe response

The review starts from the streaming JSON proposal at `989e80c1f3a`.
The scanner proof uses the generated `(*probing.Health).JSONModelScan`.
The translation adds that method, with the generator setup for the same
root used in the handler review at `f831f66b358`. The JSON model itself
is unchanged from the proposal.

Run on the VM from the repository root.

```
python3 etc/goose.py --project etcd --check
lake build +GeneratedProof.github_com.xiang90.probing +Proof.encoding.json.Results +Proof.encoding.json.Codec.Decoder__fetch_conn +Proof.encoding.json.Codec.Decoder__badStart_reader +Proof.encoding.json.Codec.Decoder__readValue_reader +Proof.encoding.json.Codec.endsInNumber +Proof.encoding.json.Init +Proof.errors.ErrStr +Proof.runtime.PkgInitFirst +Proof.runtime.PkgInitRes +Net.Proof.models_lab.jsoncodec.Linked
lake env lean notes/axiom-review/probe-worker/DirectDecode.lean
```

The decoder reads the registry under the mutex and returns the mutex
invariant intact. Its other half is read-only at nil. The proof of
`directDecoderCodec` follows the reflection calls, keeps the scanner's
captured typed nil pointer read-only, and runs the deferred recovery
handler on normal return. The premise requires a working scanner at the
nil pointer itself. A promoted method that dereferences nil would fail
this requirement.

`nilHealthScan` proves that premise with the generated method and the
linked jsoncodec scanner. `directDecode` combines the lookup with the
first read loop. `decodeHealth` instantiates the result for Health and
gives a printable error on every error return. All three print only
the standard Lean axioms. This is a conditional result.

* `codecDirect` comes from `boot_direct` or `boot_tagged`. It still
  needs to reach the worker through member startup.
* `hread` is the streaming reader contract. The HTTP instantiation
  `readOfImpl` lives in the worker review at `666d4efb1d4`.
* `healthDestination` is still open. It requires the generated
  JSONModelUnmarshal on an owned valid JSON slice, with time initialized.
  A zero Health is supplied. On either success or failure it must give
  back some Health and a printable error or nil. A type error can leave
  fields partly filled in. Only the scanner body is translated here.

This branch is for checking the proof. The production link, generated
package initialization changes, and trust-base comparison remain separate.
