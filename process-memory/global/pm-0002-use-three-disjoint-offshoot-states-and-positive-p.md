---
id: pm-0002-use-three-disjoint-offshoot-states-and-positive-p
type: constraint
status: active
coarse_node: global
created: {cycle: 1, request_id: 1}
---

In offshoot-coloring-proposition and its proof, the intersection of L(u) minus o(u) must range over the FREE vertices outside X∪O. As printed it ranges over V minus X, contradicting membership in o(u) for every u∈O and making such cells empty. The intended partition is unavailable, marked, free; the demand of an unavailable vertex is zero. Use distinct ends in the path condition (including a length-zero path would prohibit all marked singletons). Local coverage outputs ≥1, which can be trimmed to exactly one by removing colors without creating a cycle.
