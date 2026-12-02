This repo contains proofs for etcd using the Grove framework ([paper](https://people.csail.mit.edu/upamanyu/sharma-grove-extended.pdf), [repo](https://github.com/mit-pdos/perennial/)). This is experimental research code and constantly changing. An AI agent can help you understand and navigate the repo.

## License

This repository's own code, specs and proofs are under the MIT license (`LICENSE`). Code from other projects keeps its upstream license: the vendored code under `third_party/`, `models/` and `examples/dsverify/` has its license next to it. The Goose translations (`Code/`, `GeneratedProof/` and a part's `<root>/Code/` and `<root>/GeneratedProof/`) are generated from etcd, raft and other Go projects. They are derived from that code and remain under its license (Apache 2.0 for etcd, raft and the k8s btree).
