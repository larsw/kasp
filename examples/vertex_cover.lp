% Minimum vertex cover: fewest nodes such that every edge has a chosen end.
% Input: node/1 and edge/2.
{ in(X) } :- node(X).
:- edge(X,Y), not in(X), not in(Y).
#minimize { 1,X : in(X) }.
#show in/1.
