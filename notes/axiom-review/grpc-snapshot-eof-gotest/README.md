# Snapshot EOF after interrupted delivery

This tests the proposed contract in [etcd-grove #102](https://github.com/mit-pdos/etcd-grove/issues/102#issuecomment-7992734041).
From this directory, run

```sh
GOWORK=off go test -count=1 -v -trials 10000 -seed 713
GOWORK=off go test -race -count=1 -v -trials 500 -seed 102
```

The module uses the etcd pin from `examples/go.mod` and grpc-go v1.84.0.
All traffic stays in process. Each trial uses a fresh client and server.
The server sends 1–32 responses synchronously, with 512, 4096, or 17000
bytes per blob. A proxy cuts the first connection before delivery, within
the sequence, or near the last message and trailers. Controls run uncut.
The seed determines the planned cuts. Transport scheduling can change the
observed outcomes.

The test observes `Recv` above etcd's retry interceptor while draining
`SnapshotWithVersion`. A second interceptor counts stream creations below
that retry loop. Each response identifies the handler invocation and
position. The test checks the entire received prefix against that invocation.
After at least one response, EOF requires a normal handler return and exact
agreement with every successful send. It separately counts a bare EOF on
a replay before any response. `partialAfterNormal` counts the interesting
control where the handler returned successfully, the client received only
a prefix, and the stream ended with a non-EOF error.

These runs give empirical evidence for the synchronous successful-handler
case. They do not establish the contract for arbitrary server interceptors
or handlers that send after returning.
