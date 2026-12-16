% Ramsey graphs for R(3,3) = 6: graphs on n nodes with no triangle and no three nodes that are
% pairwise unconnected. They exist for n = 5 and not for n = 6.
% The constant n is the number of nodes; there is no other input.
#const n = 5.
node(1..n).
{ edge(X,Y) } :- node(X), node(Y), X < Y.
:- node(X), node(Y), node(Z), X < Y, Y < Z, edge(X,Y), edge(Y,Z), edge(X,Z).
:- node(X), node(Y), node(Z), X < Y, Y < Z, not edge(X,Y), not edge(Y,Z), not edge(X,Z).
#show edge/2.
