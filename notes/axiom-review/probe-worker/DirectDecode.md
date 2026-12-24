# First decode of a probe response

The review starts from the streaming JSON proposal at `989e80c1f3a`.
The translation adds the generated `(*probing.Health).JSONModelScan`
and `JSONModelUnmarshal` methods. It uses the handler review's generator
setup for Health and the separate time.Time generator proposal at
`77669d244bf`. The streaming JSON model is unchanged from the proposal.

Run on the VM from the repository root.

```
python3 etc/goose.py --project etcd --check
lake build +GeneratedProof.github_com.xiang90.probing +Proof.encoding.json.Results +Proof.encoding.json.Codec.Decoder__fetch_conn +Proof.encoding.json.Codec.Decoder__badStart_reader +Proof.encoding.json.Codec.Decoder__readValue_reader +Proof.encoding.json.Codec.endsInNumber +Proof.encoding.json.Init +Proof.errors.ErrStr +Proof.runtime.PkgInitFirst +Proof.runtime.PkgInitRes +Net.Proof.models_lab.jsoncodec.Linked +Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKV +Net.Proof.models_lab.jsoncodec.DecBase
lake env lean notes/axiom-review/probe-worker/DirectDecode.lean
(cd models && go test -count=1 -run '^TestTime$' ./internal/jsongenrand)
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
* The generated destination is proved by `unmarshalHealth`. It uses
  initialization of strings for case folding and time for Now. Both are
  reachable from the translated probing package, strings via jsoncodec.
  The proof takes these facts explicitly. It permits partial updates when
  a field fails. It proves ownership and error printability, without
  specifying the final values of OK or Now.
* `timeSpec` is an explicit assumption on `(*time.Time).UnmarshalText`.
  It receives a fresh zero time and a byte copy of the unquoted string.
  The temporary and a printable error or nil must come back. The pinned
  Perennial method set has that method but no translated body here.

## Why time needs its own decoder

Go 1.27.3's encoding/json uses the time handler in
`encoding/json/v2/arshal_time.go` with v1 options. The old jsongen path
called `Time.UnmarshalJSON` directly on the raw token. That rejects the
escaped Z in `{"OK":true,"Now":"2001-02-03T04:05:06\u005a"}`, changing
the branch in the probe worker. On a malformed second Now it could also
erase a successful earlier parse. The proposed generator uses
`jsoncodec.String` and only assigns the temporary on success. The
`stringEnd` lemma proves that the object walk resumes at the scanner's
end of the encoded token even when unquoting changes its length.

The time regression compares field values and error presence with Go,
including duplicate fields, offsets, escapes, fractions, null, invalid
types and year boundaries. It also compares encodings for four boundary
years. It does not assert identical error messages.

This branch is for checking the proof. The generator and streaming
model require review. Production linking, package initialization changes
and the trust-base comparison remain separate.
