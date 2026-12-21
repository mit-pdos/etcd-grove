# Per-member defrag mode

A member with `BlockingDefrag` set uses blocking defragmentation. The zero
value leaves etcd's default non-blocking implementation enabled. Members in
one deployment may choose differently. A restart reads the same member
from the deployment.

`server.ConfigOf` copies the member's bit into `server.Config`. The
`server.featureGate` proof uses ownership of a fresh feature gate to
override the two corruption checks and then `NonBlockingDefrag`. The last
feature is registered, beta and unlocked. Once the gate is frozen,
`server.serverConfig.spec` gives
`featureIs … go!"NonBlockingDefrag" (!cv.BlockingDefrag')` alongside
the two corruption settings and the unchanged lease checkpoint setting.
This establishes the selected value at the gate that storage queries.
The backend safety proof already handles both values, so callers that
need only safety can discard that extra fact.

`RandomDeployment` draws each member's bit independently. A deterministic
test constructs two opposite settings in the same deployment and inspects
both gates after both configurations have been built. It repeats the
check with corruption checks disabled and enabled. Run it from `examples/`.

```sh
go test ./etcd/dist/server -run '^TestMemberDefragMode$'
```

A successful maintenance round alone cannot tell which member handled a
defrag or which implementation it ran. The gate check distinguishes the
settings even if no defrag finishes.
